import IsoC.Headers.Reserved
import IsoC.Syntax

/-!
# Phase 4: directives and macros

C23 6.10. A file is a list of lines, and a directive is a line that begins with `#` (C23 6.10.1p2). What the files have, and when this is, comes from outside.
-/

namespace IsoC

open Grammar (Rule)

/-- What a translation asks of its surroundings. -/
structure Surroundings where
  /-- What a file, a header or a resource has, by its name. -/
  contents : String → Option (List UInt8)
  /-- Whether somebody else has put a file with this name where the headers of the implementation are. -/
  isForeign : String → Bool := fun _ => false
  /-- The date and the time of this translation, in the forms of `__DATE__` and `__TIME__`, where they are known. -/
  date : Option String := none
  time : Option String := none

/-- C23 6.10.5.1p9, 6.10.5.1p10, 6.2.1p1/8 -/
structure Macro where
  /-- None for one that is like an object (C23 6.2.1p1/9). -/
  parameters : Option (List String) := none
  /-- Whether `...` is the last parameter. -/
  isVariadic : Bool := false
  /-- Its replacement list. -/
  body : List Token
  /-- Whether a header of ours has defined it. -/
  isOurs : Bool := false
deriving Inhabited

/-- What the directives so far have made (C23 5.2.1.1p1/4). -/
structure Preprocessed where
  /-- C23 6.10.5.6p1/1, 6.10.5.6p1/2 -/
  macros : Std.HashMap String Macro := {}
  /-- The tokens so far, the last one first. -/
  tokens : List Token := []
  /-- The pragmas of the standard behind the last token. -/
  pragmas : List (String × String) := []
  /-- What `#warning` has said (C23 6.10.7p1). -/
  messages : List String := []
  /-- The files that are read only once. -/
  once : List String := []
  /-- The names that headers have brought so far (C23 7.1.3p1/6, 7.1.3p1/8), and the macros of the program that have the name of a keyword. -/
  reserved : Std.HashSet String := {}
  keywordMacros : List String := []
  /-- The first thing without a meaning behind which it goes on. -/
  noted : Option Stop := none
  /-- Which names of our headers are macros, as far as anybody has asked, where the text leaves it open. -/
  isMacro : Std.HashMap String Bool := {}
  /-- Whether `__LINE__` is used anywhere, so that it can be seen which line something has. -/
  usesLine : Bool := false

/-- What the preprocessor does: it can ask, and it can stop. -/
abbrev Preprocess := ReaderT (Profile × Surroundings) (StateT Preprocessed Open)

/-- Something has no meaning, and what follows can be read all the same: it is said when nothing breaks a rule of syntax or a constraint (C23 5.2.1.3p1/1). -/
def note (clause : String) (paragraph : Nat) : Preprocess Unit := modify fun state => { state with noted := state.noted <|> some (.undefined ⟨clause, paragraph⟩) }

/-- One token that some characters are, when they are one and nothing else. -/
def tokenOf? (profile : Profile) (like : Token) (text : String) : Option Token :=
  let characters := text.toList.toArray
  match tokensOf profile ⟨like.file, characters, Array.replicate characters.size like.line⟩ with
  | .ok [token] => if token.kind = .newLine || token.hasSpace then none else some { token with hasSpace := like.hasSpace, line := like.line, file := like.file }
  | _ => none

/-- Whether a token is this punctuator. -/
def Token.isSign (token : Token) (text : String) : Bool :=
  token.kind = .punctuator && usualSpelling token.text = text

/-! ## Replacement -/

/-- What is scanned for macros: a token, or the place behind the replacement of one, up to which its name isn't replaced (C23 6.10.5.5p2). -/
inductive Scanned where
  | token (token : Token)
  | behind (definition : String)
deriving Inhabited

/-- A token as `#` and `##` find it: a keyword with two spellings has either one there (C23 6.4.2p3/8). Nobody says which other one `true` and `false` could have, and they stay as they are. -/
def respelled (token : Token) : Preprocess Token := do
  if token.kind ≠ .identifier then return token
  match alternateKeywords.findSome? fun (one, other) => if token.text = one then some other else if token.text = other then some one else none with
  | some other => if (← ask "6.4.2" 3 2) = 1 then return { token with text := other } else return token
  | none => return token

/-- The tokens of an argument without white space around them, with single spaces between them (C23 6.10.5.3p3/1 to 6.10.5.3p3/4). In a literal there is a `\` in front of each `"` and `\`, and where the profile says so not in front of a
universal character name. -/
def stringized (profile : Profile) (argument : List Token) : String :=
  let spelled (token : Token) : String :=
    if token.kind = .string || token.kind = .character then
      let characters := token.text.toList.toArray
      String.ofList ((List.range characters.size).flatMap fun at_ =>
        let c := characters.getD at_ ' '
        let isUniversal := (universalAt characters at_).isSome && !profile.translation.escapesUniversal
        if c = '"' || (c = '\\' && !isUniversal) then ['\\', c] else [c])
    else token.spelled
  let text := (argument.filter (·.kind ≠ .placemarker)).zipIdx.foldl
    (fun (text : String) (token, at_) => text ++ (if token.hasSpace && at_ ≠ 0 then " " else "") ++ spelled token) ""
  "\"" ++ text ++ "\""

/-- A part of a replacement list in which the parameters are replaced: a token, or a `##` of the list itself (C23 6.10.5.4p3). -/
inductive Piece where
  | token (token : Token)
  | paste
deriving Inhabited

/-- Two tokens as one (C23 6.10.5.4p3/2, 6.10.5.4p3/3). -/
def pasted (left right : Token) : Preprocess Token := do
  if left.kind = .placemarker then return { right with hasSpace := left.hasSpace }
  if right.kind = .placemarker then return left
  let (left, right) := (← respelled left, ← respelled right)
  let text := left.spelled ++ right.spelled
  let (profile, _) ← read
  match tokenOf? profile left text with
  | none => undefined "6.10.5.4" 3
  | some token =>
    -- What looks like a universal character name only now (C23 5.2.1.2p1/12).
    let count (text : String) : Nat :=
      let characters := text.toList.toArray
      ((List.range characters.size).filter fun at_ => (universalAt characters at_).isSome).length
    if count text ≠ count left.spelled + count right.spelled then undefined "5.2.1.2" 1
    return token

/-- Every `##` of a list, in an order that nobody knows (C23 6.10.5.4p3/5, 6.10.5.4p3/1, 6.10.5.4p3/4, 6.10.5.4p1). -/
def pasteAll (pieces : List Piece) : Preprocess (List Token) :=
  let rec go (fuel : Nat) (pieces : List Piece) : Preprocess (List Token) := do
    let places := pieces.zipIdx.filterMap fun (piece, at_) => match piece with
      | .paste => some at_
      | .token _ => none
    match fuel, places with
    | 0, _ | _, [] => return pieces.filterMap fun piece => match piece with
      | .token token => some token
      | .paste => none
    | fuel + 1, _ =>
      let at_ := places.getD (← ask "6.10.5.4" 3 places.length) 0
      match pieces[at_ - 1]?, pieces[at_ + 1]? with
      | some (.token left), some (.token right) =>
        let one ← pasted left right
        go fuel (pieces.take (at_ - 1) ++ [.token one] ++ pieces.drop (at_ + 2))
      | _, _ => refuse "6.10.5.4" 1
  go pieces.length pieces

/-- What the parameters of a macro stand for in one invocation: the tokens of an argument, and the same after all macros in them are replaced (C23 6.10.5.2p4). -/
abbrev Arguments := List (String × List Token × List Token)

/-- The list up to the parenthesis that closes one, and what stands behind it. -/
def closed : List Token → (depth : Nat) → (inside : List Token) → Option (List Token × List Token)
  | [], _, _ => none
  | token :: rest, depth, inside =>
    if token.isSign "(" then closed rest (depth + 1) (token :: inside)
    else if token.isSign ")" then
      match depth with
      | 0 => some (inside.reverse, rest)
      | depth + 1 => closed rest depth (token :: inside)
    else closed rest depth (token :: inside)

/-- Tokens where a parameter stood, the first one with the white space of that (C23 6.10.5.2p4). -/
def inPlaceOf (parameter : Token) : List Token → List Token
  | [] => []
  | first :: rest => { first with hasSpace := parameter.hasSpace } :: rest

/-- C23 6.10.5.4p2: nothing beside a `##` is a placemarker. -/
def orPlacemarker (parameter : Token) : List Token → List Token
  | [] => [{ parameter with kind := .placemarker, text := "" }]
  | own => own

/-- The replacement list with the arguments in place of the parameters (C23 6.10.5.2, 6.10.5.3, 6.10.5.4p2, 6.10.5.2p1, 6.10.5.2p2/1, 6.10.5.2p2/2, 6.10.5.2p3/1 to 6.10.5.2p3/3, 6.10.5.2p4/1 to 6.10.5.2p4/5, 6.10.5.2p7/1 to 6.10.5.2p7/3,
6.10.5.3p4/1 to 6.10.5.3p4/3, 6.10.5.1p5, 6.10.5.3p1, 6.10.5.4p1), without placemarkers only where `isWhole`. -/
def substituted (fuel : Nat) (arguments : Arguments) (isLikeFunction : Bool) (body : List Token) (found : List Piece) : Preprocess (List Piece) := do
  let (profile, _) ← read
  match fuel, body with
  | 0, _ | _, [] => return found.reverse
  | fuel + 1, token :: rest =>
    let isPasted := (match found with | .paste :: _ => true | _ => false) || (rest.head?.map (·.isSign "##")).getD false
    let put (tokens : List Token) (rest : List Token) : Preprocess (List Piece) :=
      substituted fuel arguments isLikeFunction rest ((tokens.map Piece.token).reverse ++ found)
    -- `#` makes a string literal of the parameter behind it (C23 6.10.5.3p2).
    if isLikeFunction && token.isSign "#" then
      let (argument, rest) ← match rest with
        | next :: rest =>
          if next.text = "__VA_OPT__" then
            let (own, rest) ← optional fuel rest
            pure (own, rest)
          else match arguments.lookup next.text with
            | some (own, _) => pure (own, rest)
            | none => refuse "6.10.5.3" 1
        | [] => refuse "6.10.5.3" 1
      let text := stringized profile (← argument.mapM respelled)
      match tokenOf? profile token text with
      | some own => if own.kind = .string then put [own] rest else undefined "6.10.5.3" 4
      | none => undefined "6.10.5.3" 4
    else if token.isSign "##" then
      if found.isEmpty || rest.isEmpty then refuse "6.10.5.4" 1
      substituted fuel arguments isLikeFunction rest (.paste :: found)
    else if token.kind = .identifier && token.text = "__VA_OPT__" && isLikeFunction then
      let (own, rest) ← optional fuel rest
      put (inPlaceOf token own) rest
    else match if token.kind = .identifier then arguments.lookup token.text else none with
      | some (own, expanded) => put (inPlaceOf token (if isPasted then orPlacemarker token own else expanded)) rest
      | none => put [token] rest
where
  /-- What stands for `__VA_OPT__(…)` (C23 6.10.5.2p7): a placemarker where the variable arguments have nothing, and otherwise what is in the parentheses, with the arguments in it. -/
  optional (fuel : Nat) (rest : List Token) : Preprocess (List Token × List Token) := do
    match rest with
    | open_ :: rest =>
      if !open_.isSign "(" then refuse "6.10.5.2" 3
      let some (inside, rest) := closed rest 0 [] | refuse "6.10.5.2" 3
      if inside.any (·.text = "__VA_OPT__") then refuse "6.10.5.2" 3
      match arguments.lookup "__VA_ARGS__" with
      | none => refuse "6.10.5.1" 5
      | some (_, expanded) =>
        if (expanded.filter (·.kind ≠ .placemarker)).isEmpty then return ([{ open_ with kind := .placemarker, text := "" }], rest)
        else
          match fuel with
          | 0 => return ([], rest)
          | fuel + 1 =>
            let own ← pasteAll (← substituted fuel arguments true inside [])
            return (orPlacemarker open_ own, rest)
    | [] => refuse "6.10.5.2" 3

/-- The arguments of an invocation, up to its closing parenthesis, and the ends of other replacements that stood between (C23 6.10.5.1p10/7, 6.10.5.1p11/1 to 6.10.5.1p11/3). None where there is no such parenthesis (C23 6.10.5.1p10/8). -/
def argumentsOf : List Scanned → (depth : Nat) → (current : List Token) → (found : List (List Token)) → (passed : List String) →
    Option (List (List Token) × List String × List Scanned)
  | [], _, _, _, _ => none
  | .behind definition :: rest, depth, current, found, passed => argumentsOf rest depth current found (definition :: passed)
  | .token token :: rest, depth, current, found, passed =>
    if token.isSign "(" then argumentsOf rest (depth + 1) (token :: current) found passed
    else if token.isSign ")" then
      match depth with
      | 0 => some ((current.reverse :: found).reverse, passed.reverse, rest)
      | depth + 1 => argumentsOf rest depth (token :: current) found passed
    else if token.isSign "," && depth = 0 then argumentsOf rest depth [] (current.reverse :: found) passed
    else argumentsOf rest depth (token :: current) found passed

/-- Whether the next token is an opening parenthesis: what stands behind it, and the ends of replacements in front of it. -/
def openedBy : List Scanned → (passed : List String) → Option (List String × List Scanned)
  | .behind definition :: rest, passed => openedBy rest (definition :: passed)
  | .token token :: rest, passed => if token.isSign "(" then some (passed.reverse, rest) else none
  | [], _ => none

/-- The arguments by the names of the parameters. Those behind the last name are one, with their commas (C23 6.10.5.1p12/1, 6.10.5.1p12/2, 6.10.5.1p4/1, 6.10.5.1p4/2, 6.10.5.2p6). -/
def matched (definition : Macro) (names : List String) (actual : List (List Token)) : Preprocess (List (String × List Token)) := do
  -- `f()` has one argument without tokens, or none at all.
  let actual := if names.isEmpty && actual = [[]] then [] else actual
  if definition.isVariadic then
    if actual.length < names.length then refuse "6.10.5.1" 4
    let comma : Token := { kind := .punctuator, text := "," }
    let rest := actual.drop names.length
    let variadic := rest.tail.foldl (fun all own => all ++ comma :: own) (rest.head?.getD [])
    return names.zip actual ++ [("__VA_ARGS__", variadic)]
  else
    if actual.length ≠ names.length then refuse "6.10.5.1" 4
    return names.zip actual

/-- The character string literal for a name. -/
def quoted (text : String) : String :=
  "\"" ++ String.ofList (text.toList.flatMap fun c => if c = '"' || c = '\\' then ['\\', c] else [c]) ++ "\""

/-- The macros that are another thing each time, and what they stand for (C23 6.10.10.2p1/4, 6.10.10.2p1/5). -/
def changing (token : Token) : Option Token :=
  match token.text with
  | "__FILE__" => some { token with kind := .string, text := quoted token.file }
  | "__LINE__" => some { token with kind := .number, text := toString token.line }
  | _ => none

/-- The operators of conditions, which stand nowhere else (C23 6.10.2p11/2). -/
def isOnlyForConditions (name : String) : Bool := ["__has_include", "__has_embed", "__has_c_attribute"].contains name

/-- What two kinds of macros of our headers ask of their arguments: an integer constant that fits into the type (C23 7.22.5.1p2), and behind the first one of `va_start` balanced parentheses and tokens (C23 7.16.2.5p4/2). -/
def checkOurs (name : String) (arguments : Arguments) : Preprocess Unit := do
  let (profile, _) ← read
  if let some type := Headers.ofConstant profile name then
    let value : Option (Nat × Bool × String) := match arguments.map (fun (_, _, own) => own) with
      | [[own]] => if own.kind = TokenKind.number then integerConstant? profile own.text else none
      | _ => none
    match value with
    | some (n, _, "") => if profile.integers.greatestOf type < n then note "7.22.5.1" 2
    | _ => note "7.22.5.1" 2
  if name = "va_start" then
    let more := ((arguments.lookup "__VA_ARGS__").map (·.2)).getD []
    let depth := more.foldl (fun (depth : Option Int) own => depth.bind fun depth =>
      if own.isSign "(" then some (depth + 1) else if own.isSign ")" then (if depth = 0 then none else some (depth - 1)) else some depth) (some 0)
    if depth ≠ some 0 || more.any fun own => own.kind ≠ .punctuator && (lexemeOf profile own false).toOption.isNone then note "7.16.2.5" 4

/-- All macros in some tokens replaced, and what comes out of that scanned again with what follows (C23 6.10.5.5). `active` are the macros in whose replacement the scan is (C23 6.10.5.1p4/3, 6.10.5.1p9/4, 6.10.5.5p1/1, 6.10.5.5p1/2,
6.10.5.5p2/1, 6.10.5.5p2/2, 6.10.6p3/4, 7.1.4p1/4 to 7.1.4p1/6). -/
def replaced (fuel : Nat) (isInLine : Bool) (items : List Scanned) (active : List String) (found : List Token) : Preprocess (List Token) :=
  match fuel, items with
  | 0, _ => unsupported "5.3.5.2" 1
  | _, [] => return found.reverse
  | fuel + 1, .behind definition :: rest => replaced fuel isInLine rest (active.erase definition) found
  | fuel + 1, .token token :: rest => do
    let keep := replaced fuel isInLine rest active (token :: found)
    if token.kind ≠ .identifier || token.isSpent then keep
    else if isOnlyForConditions token.text then undefined "6.10.2" 11
    else if let some own := changing token then
      -- Which line it has that stands on several (C23 6.10.6p3/1).
      let down ← if token.text = "__LINE__" && token.more ≠ 0 then ask "6.10.6" 3 (token.more + 1) else pure 0
      replaced fuel isInLine rest active ((if down = 0 then own else { own with text := toString (token.line + down) }) :: found)
    else match (← get).macros[token.text]? with
      | none => keep
      | some definition =>
        -- C23 7.1.2p5/4
        if definition.isOurs && !(← get).keywordMacros.isEmpty then note "7.1.2" 5
        if active.contains token.text then replaced fuel isInLine rest active ({ token with isSpent := true } :: found)
        else
          let placed (line : Nat) (body : List Token) : List Scanned :=
            (inPlaceOf token (body.map fun own => if own.file = "" then { own with line, file := token.file } else own)).map .token
          match definition.parameters with
          | none =>
            let body ← pasteAll (← substituted (definition.body.length + 1) [] false definition.body [])
            replaced fuel isInLine (placed token.line (body.filter (·.kind ≠ .placemarker)) ++ .behind token.text :: rest) (token.text :: active) found
          | some names =>
            match openedBy rest [] with
            | none => keep
            | some (front, inside) =>
              match argumentsOf inside 0 [] [] [] with
              | none => if isInLine then refuse "6.10.5.1" 4 else undefined "6.10.5.1" 11
              | some (actual, passed, rest) =>
                let passed := front ++ passed
                let actual ← matched definition names actual
                -- Which line the invocation has that takes up several (C23 6.10.6p3/3).
                let lines := (token.line :: actual.flatMap fun (_, own) => own.map (·.line)).eraseDups
                let which ← if (← get).usesLine then ask "6.10.6" 3 lines.length else pure 0
                let line := lines.getD which token.line
                -- An argument is replaced as if nothing else followed (C23 6.10.5.2p4/6).
                let inner := active.filter fun own => !passed.contains own
                let arguments ← actual.mapM fun (name, own) => do
                  return (name, own, ← replaced fuel true (own.map .token) inner [])
                if definition.isOurs then checkOurs token.text arguments
                let body ← pasteAll (← substituted (definition.body.length + 1) arguments true definition.body [])
                -- Where the arguments go on behind another replacement, nobody knows whether this one is in that (C23 6.10.5.5p2, J.1p1/25).
                let isNested ← if passed.isEmpty then pure false else (· = 1) <$> ask "6.10.5.5" 2 2
                let behind := if isNested then passed.map Scanned.behind else []
                let active := if isNested then active else inner
                replaced fuel isInLine (placed line (body.filter (·.kind ≠ .placemarker)) ++ .behind token.text :: (behind ++ rest)) (token.text :: active) found

/-- So many steps are enough for every list of macros that somebody writes; one with more is not read (C23 5.3.5.2). -/
def mostSteps : Nat := 2 ^ 40

/-- Some tokens with all macros in them replaced (C23 6.10.5.5). -/
def expand (isInLine : Bool) (tokens : List Token) : Preprocess (List Token) :=
  replaced mostSteps isInLine (tokens.map .token) [] []

/-! ## Conditions -/

/-- A value in a condition: every type acts as `intmax_t` or as `uintmax_t` (C23 6.10.2p13/5). -/
structure ConditionValue where
  value : Int
  isUnsigned : Bool := false
deriving Inhabited

/-- C23 6.6p4: a constant expression has a value that its type can represent; what is unsigned wraps around. -/
def ConditionValue.made (width : Nat) (value : Int) (isUnsigned : Bool) : Except Stop ConditionValue :=
  if isUnsigned then .ok ⟨value % 2 ^ width, true⟩
  else if -(2 ^ (width - 1) : Int) ≤ value ∧ value < 2 ^ (width - 1) then .ok ⟨value, false⟩
  else refuse "6.6" 4

/-- What an expression of a condition is, by its productions (C23 6.10.2p13/4). `decides` is whether it is evaluated at all (C23 6.10.2p3). -/
def conditionValue (profile : Profile) (tokens : Array Lexeme) (fuel : Nat) (tree : Tree Rule) (isEvaluated : Bool) : Except Stop ConditionValue := do
  let width := 64
  match fuel with
  | 0 => unsupported "6.10.2" 13
  | fuel + 1 =>
    let value (tree : Tree Rule) := conditionValue profile tokens fuel tree isEvaluated
    let text (at_ : Nat) := ((tokens[at_]?).map (·.text)).getD ""
    let both (a b : Tree Rule) (own : Int → Int → Int) : Except Stop ConditionValue := do
      let (x, y) := (← value a, ← value b)
      let isUnsigned := x.isUnsigned || y.isUnsigned
      let wrap (n : Int) := if isUnsigned then n % 2 ^ width else n
      let result := own (wrap x.value) (wrap y.value)
      if isEvaluated then ConditionValue.made width result isUnsigned else return ⟨0, isUnsigned⟩
    let compared (a b : Tree Rule) (own : Int → Int → Bool) : Except Stop ConditionValue := do
      let (x, y) := (← value a, ← value b)
      let wrap (n : Int) := if x.isUnsigned || y.isUnsigned then n % 2 ^ width else n
      return ⟨if own (wrap x.value) (wrap y.value) then 1 else 0, false⟩
    let truth (holds : Bool) : ConditionValue := ⟨if holds then 1 else 0, false⟩
    match tree with
    | .node .primaryExpression 1 [.part at_ _] =>
      match tokens[at_]? with
      | some token =>
        if token.text.front.isDigit then
          -- All extended types are as `intmax_t` and `uintmax_t` here, too (C23 6.10.2p13/5).
          let own : Option (Nat × Bool × String) := match extendedSuffix? profile token.text with
            | some (isSigned, number) =>
              (integerConstant? profile (token.text.dropEnd (IntegerType.extendedSuffix isSigned number).length).toString).map fun (own : Nat × Bool × String) => (own.1, own.2.1, if isSigned then "" else "u")
            | none => integerConstant? profile token.text
          match own with
          | none => refuse "6.10.2" 3
          | some (n, isDecimal, suffix) =>
            let isUnsigned := suffix.toList.any fun c => c = 'u' || c = 'U'
            if n < 2 ^ (width - 1) then return ⟨n, isUnsigned⟩
            if n < 2 ^ width && (isUnsigned || !isDecimal) then return ⟨n, true⟩
            refuse "6.4.5.1" 2
        else if token.text.endsWith "'" then
          let (value, _) ← characterConstant profile token.text
          -- Whether it has that value here, and can be negative, is up to the implementation (C23 6.10.2p13/7, 6.10.2p13/8).
          if !profile.translation.hasSameCharacters then unsupported "6.10.2" 13
          return ⟨value, false⟩
        else refuse "6.10.2" 3
      | none => refuse "6.10.2" 3
    | .node .primaryExpression 3 [_, inner, _] => value inner
    | .node .unaryExpression 3 [.node .unaryOperator _ [.part at_ _], operand] =>
      let own ← value operand
      match text at_ with
      | "+" => return own
      | "-" => ConditionValue.made width (-own.value) own.isUnsigned
      | "~" => ConditionValue.made width (-own.value - 1) own.isUnsigned
      | "!" => return truth (own.value = 0)
      | _ => refuse "6.10.2" 3
    | .node .multiplicativeExpression 0 [inner] => value inner
    | .node .multiplicativeExpression way [a, _, b] =>
      if way = 1 then both a b (· * ·)
      else
        if isEvaluated && (← value b).value = 0 then refuse "6.6" 4
        both a b (if way = 2 then Int.tdiv else Int.tmod)
    | .node .additiveExpression 1 [a, _, b] => both a b (· + ·)
    | .node .additiveExpression 2 [a, _, b] => both a b (· - ·)
    | .node .shiftExpression way [a, _, b] => do
      let (x, y) := (← value a, ← value b)
      if !isEvaluated then return ⟨0, x.isUnsigned⟩
      if y.value < 0 ∨ width ≤ y.value then undefined "6.5.8" 3
      if way = 1 then
        if !x.isUnsigned && (x.value < 0 || 2 ^ (width - 1) ≤ x.value * 2 ^ y.value.toNat) then undefined "6.5.8" 4
        ConditionValue.made width (x.value * 2 ^ y.value.toNat) x.isUnsigned
      else if 0 ≤ x.value then return ⟨x.value / 2 ^ y.value.toNat, x.isUnsigned⟩
      else return ⟨profile.integers.shiftedRight x.value y.value.toNat, false⟩
    | .node .relationalExpression way [a, _, b] =>
      compared a b fun x y => match way with
        | 1 => x < y
        | 2 => y < x
        | 3 => x ≤ y
        | _ => y ≤ x
    | .node .equalityExpression way [a, _, b] => compared a b fun x y => if way = 1 then x = y else x ≠ y
    | .node .andExpression 1 [a, _, b] => both a b (bitwise Nat.land)
    | .node .exclusiveOrExpression 1 [a, _, b] => both a b (bitwise Nat.xor)
    | .node .inclusiveOrExpression 1 [a, _, b] => both a b (bitwise Nat.lor)
    | .node .logicalAndExpression 1 [a, _, b] =>
      let x ← value a
      let y ← conditionValue profile tokens fuel b (isEvaluated && x.value ≠ 0)
      return truth (x.value ≠ 0 && y.value ≠ 0)
    | .node .logicalOrExpression 1 [a, _, b] =>
      let x ← value a
      let y ← conditionValue profile tokens fuel b (isEvaluated && x.value = 0)
      return truth (x.value ≠ 0 || y.value ≠ 0)
    | .node .conditionalExpression 1 [a, _, b, _, c] =>
      let x ← value a
      let y ← conditionValue profile tokens fuel b (isEvaluated && x.value ≠ 0)
      let z ← conditionValue profile tokens fuel c (isEvaluated && x.value = 0)
      let isUnsigned := y.isUnsigned || z.isUnsigned
      if !isEvaluated then return ⟨0, isUnsigned⟩
      ConditionValue.made width (if x.value ≠ 0 then y.value else z.value) isUnsigned
    | .node .expression 1 _ => refuse "6.6" 3
    | .node .assignmentExpression 1 _ => refuse "6.6" 3
    | .node _ _ [inner] => value inner
    | _ => refuse "6.10.2" 3
where
  bitwise (own : Nat → Nat → Nat) (x y : Int) : Int :=
    let result : Int := own (x % 2 ^ 64).toNat (y % 2 ^ 64).toNat
    if 0 ≤ x ∧ 0 ≤ y then result else if result < 2 ^ 63 then result else result - 2 ^ 64

/-- The names of the attributes that `__has_c_attribute` knows (C23 6.10.2p9, 6.7.13.3p2, 6.7.13.4p3/1, 6.7.13.5p4, 6.7.13.6p2, 6.7.13.7p5, 6.7.13.8.2p2, 6.7.13.8.3p2). -/
def knownAttributes : List (String × String) :=
  [("deprecated", "202311L"), ("fallthrough", "202311L"), ("maybe_unused", "202311L"), ("nodiscard", "202311L"), ("noreturn", "202311L"), ("_Noreturn", "202311L"), ("reproducible", "202311L"),
    ("unsequenced", "202311L")]

/-- A name between `__` and `__` means the same as without them (C23 6.10.1p5, 6.7.13.2p5). -/
def withoutUnderscores (name : String) : String :=
  if name.startsWith "__" && name.endsWith "__" && 4 < name.length then ((name.drop 2).dropEnd 2).toString else name

end IsoC
