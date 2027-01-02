import IsoC.Preprocess

/-!
# Directives

C23 6.10.2 to 6.10.11: conditional inclusion, other files and resources, definitions, lines, errors and pragmas; and with them all of phase 4 for a file.
-/

namespace IsoC

open Grammar (Rule)

/-- A group of a condition that is open (C23 6.10.2p17). -/
structure Condition where
  /-- Whether the group that is read now is processed. -/
  isActive : Bool
  /-- Whether one of its groups has been, or none can be since all around it is skipped. -/
  isDone : Bool
  hasElse : Bool := false

/-- What is processed of a file, and by which name and line its tokens go (C23 6.10.6). -/
structure Place.InFile where
  name : String
  presumed : String
  /-- What is added to the number of a line. -/
  offset : Int := 0
  /-- How many files are open around it. -/
  depth : Nat := 0

/-- Whether a name is that of a macro. -/
def isDefined (name : String) : Preprocess Bool := do
  -- These three are treated as if they were the names of macros (C23 6.10.2p11/1), and the two that change are some.
  if ["__has_include", "__has_embed", "__has_c_attribute", "__FILE__", "__LINE__"].contains name then return true
  match (← get).macros[name]?, Headers.macroOrIdentifier name with
  | some own, some ⟨clause, paragraph⟩ =>
    if !own.isOurs then return true
    if let some known := (← get).isMacro[name]? then return known
    let isMacro := (← ask clause paragraph 2) = 0
    modify fun state => { state with isMacro := state.isMacro.insert name isMacro }
    return isMacro
  | found, _ => return found.isSome

/-- The name between the two signs around it. -/
def insideOf (text : String) : String :=
  ((text.drop 1).dropEnd 1).toString

/-- The header name that some tokens are, and whether it stands between quotation marks; with what follows it. Tokens between `<` and `>` are one name, with a space where there is white space between
them (C23 6.10.3p4/7). -/
def headerNameOf (tokens : List Token) : Option (String × Bool × List Token) :=
  match tokens with
  | [] => none
  | first :: rest =>
    if first.kind = .headerName then some (insideOf first.text, first.text.startsWith "\"", rest)
    else if first.kind = .string && first.text.startsWith "\"" then some (insideOf first.text, true, rest)
    else if first.isSign "<" then
      let inside := rest.takeWhile fun own => !own.isSign ">"
      match rest.drop inside.length with
      | [] => none
      | _ :: rest =>
        let text := inside.zipIdx.foldl (fun (text : String) (own, at_) => text ++ (if own.hasSpace && at_ ≠ 0 then " " else "") ++ own.text) ""
        some (text, false, rest)
    else none

/-- Where a header, a file or a resource is that has this name, and what it has (C23 6.10.3p2/1 to 6.10.3p2/4, 6.10.3p3/1 to 6.10.3p3/4, 6.10.3p3/6, 6.10.3p3/7, 6.10.4.1p8/1 to 6.10.4.1p8/4, 6.10.4.1p9/1 to 6.10.4.1p9/7). What stands
between quotation marks is looked for as if it stood between `<` and `>` when it isn't found in the first way (C23 6.10.3p3/5). -/
def search (from_ name : String) (isQuoted : Bool) : Preprocess (Option (String × List UInt8)) := do
  let (profile, surroundings) ← read
  let places := (if isQuoted then profile.translation.findFile from_ name else []) ++ profile.translation.findHeader name
  return places.findSome? fun place => (surroundings.contents place).map (place, ·)

/-- The tokens of a header name as a directive has them: as they are where they have one of the two forms, and otherwise with all macros replaced (C23 6.10.3p4/1 to 6.10.3p4/6, 6.10.2p5, 6.10.4.1p11/1 to 6.10.4.1p11/7). -/
def resolvedName (tokens : List Token) : Preprocess (Option (String × Bool × List Token)) := do
  match tokens with
  | first :: _ => if first.kind = .headerName then return headerNameOf tokens
  | [] => pure ()
  return headerNameOf (← expand true tokens)

/-! ## Resources -/

/-- The parameters of `#embed` (C23 6.10.1p4/1, 6.10.1p4/2, 6.10.4.1p12, 6.10.4.1p2), each with the tokens in its parentheses. -/
def embedParameters (fuel : Nat) (tokens : List Token) (found : List (String × Option (List Token))) : Preprocess (List (String × Option (List Token))) := do
  match fuel, tokens with
  | 0, _ | _, [] => return found.reverse
  | fuel + 1, first :: rest =>
    if first.kind ≠ .identifier then refuse "6.10.1" 1
    let (name, rest) ← match rest with
      | sign :: second :: rest' =>
        if sign.isSign "::" then
          if second.kind ≠ .identifier then refuse "6.10.1" 1
          pure (first.text ++ "::" ++ second.text, rest')
        else pure (withoutUnderscores first.text, rest)
      | _ => pure (withoutUnderscores first.text, rest)
    match rest with
    | open_ :: inside =>
      if open_.isSign "(" then
        let some (own, rest) := closed inside 0 [] | refuse "6.10.1" 1
        embedParameters fuel rest ((name, some own) :: found)
      else embedParameters fuel rest ((name, none) :: found)
    | [] => return ((name, none) :: found).reverse

/-- Whether all of these are parameters that are known, each with what it has to have and only once (C23 6.10.1p9, 6.10.4.2p1/1 to 6.10.4.2p1/5, 6.10.4.3p1/1 to 6.10.4.3p1/3, 6.10.4.4p1/1 to 6.10.4.4p1/3, 6.10.4.5p1/1 to 6.10.4.5p1/3). None
where there is an unknown one (C23 6.10.4.1p4/1, 6.10.4.1p4/2, 6.10.4.1p12/1, 6.10.4.1p12/2). -/
def areKnown (parameters : List (String × Option (List Token))) : Except Stop Bool := do
  for (name, clause, place) in [("limit", "6.10.4.2", 1), ("suffix", "6.10.4.3", 1), ("prefix", "6.10.4.4", 1), ("if_empty", "6.10.4.5", 1)] do
    let own := parameters.filter (·.1 = name)
    if 1 < own.length || own.any (·.2.isNone) then refuse clause place
  return parameters.all fun (name, _) => ["limit", "suffix", "prefix", "if_empty"].contains name

/-! ## Conditions -/

/-- Parenthesized tokens behind a unary operator of a condition, and the rest. -/
def parenthesized (clause : String) (paragraph : Nat) : List Token → Preprocess (List Token × List Token)
  | open_ :: rest => do
    if !open_.isSign "(" then refuse clause paragraph
    let some own := closed rest 0 [] | refuse clause paragraph
    return own
  | [] => refuse clause paragraph

mutual

/-- What the value of a condition is (C23 6.10.2p13/1 to 6.10.2p13/3, 6.10.2p13/6): the unary operators first, then the macros; every name that is left is 0, but for `true`, which is 1 (C23 6.10.2p3). -/
def conditionOf (fuel : Nat) (inFile : Place.InFile) (tokens : List Token) (canAsk : Bool) : Preprocess Int := do
  let (profile, _) ← read
  let tokens ← expand true (← operators fuel inFile tokens [] canAsk)
  if tokens.any fun own => own.kind = .identifier && own.text = "defined" then undefined "6.10.2" 13
  let tokens := tokens.map fun own =>
    if own.kind = .identifier then { own with kind := .number, text := if own.text = "true" then "1" else "0" } else own
  if tokens.isEmpty then refuse "6.10.2" 3
  -- C23 6.10.2p10
  let lexemes := (← ((lexemesOf profile tokens).mapError fun why => if why = .refused ⟨"6.4.1", 2⟩ then .refused ⟨"6.10.2", 10⟩ else why : Except Stop (List Lexeme))).toArray
  match (phrases lexemes).parse .constantExpression {} with
  | .error _ => refuse "6.10.2" 3
  | .ok (tree, _) => return (← (conditionValue profile lexemes (lexemes.size * 32 + 32) tree true : Except Stop ConditionValue)).value

/-- `defined`, `__has_include`, `__has_embed` and `__has_c_attribute` as the numbers that they give (C23 6.10.2p4 to 6.10.2p9, 6.10.2p1, 6.10.2p6/1 to 6.10.2p6/3, 6.10.2p7/1 to 6.10.2p7/6, 6.10.2p9/1, 6.10.2p9/2, 6.10.4.2p2). -/
def operators (fuel : Nat) (inFile : Place.InFile) (tokens : List Token) (found : List Token) (canAsk : Bool) : Preprocess (List Token) := do
  match fuel, tokens with
  | 0, _ | _, [] => return found.reverse
  | fuel + 1, token :: rest =>
    let number (value : String) (rest : List Token) : Preprocess (List Token) :=
      operators fuel inFile rest ({ token with kind := .number, text := value } :: found) canAsk
    if token.kind ≠ .identifier then operators fuel inFile rest (token :: found) canAsk
    else match token.text with
      | "defined" =>
        if !canAsk then refuse "6.10.4.2" 2
        let asked := match rest with
          | open_ :: name :: close :: rest' => if open_.isSign "(" then (if close.isSign ")" then some (name, rest') else none) else some (open_, name :: close :: rest')
          | name :: rest' => some (name, rest')
          | [] => none
        match asked with
        | some (name, rest) =>
          if name.kind ≠ .identifier then undefined "6.10.2" 13
          number (if ← isDefined name.text then "1" else "0") rest
        | none => undefined "6.10.2" 13
      | "__has_include" =>
        let (own, rest) ← parenthesized "6.10.2" 6 rest
        let some (name, isQuoted, []) ← resolvedName own | refuse "6.10.2" 6
        number (if (← search inFile.name name isQuoted).isSome then "1" else "0") rest
      | "__has_embed" =>
        let (own, rest) ← parenthesized "6.10.2" 7 rest
        let some (name, isQuoted, parameters) ← resolvedName own | refuse "6.10.2" 7
        let parameters ← embedParameters parameters.length parameters []
        let isKnown ← (areKnown parameters : Except Stop Bool)
        match ← search inFile.name name isQuoted with
        | some (_, data) =>
          if !isKnown then number "0" rest
          else
            let count ← limited fuel inFile parameters data.length
            number (if count = 0 then "2" else "1") rest
        | none => number "0" rest
      | "__has_c_attribute" =>
        let (own, rest) ← parenthesized "6.10.2" 9 rest
        match own with
        | [name] =>
          if name.kind ≠ .identifier then refuse "6.10.2" 9
          number ((knownAttributes.lookup (withoutUnderscores name.text)).getD "0") rest
        | [first, sign, second] =>
          if first.kind ≠ .identifier || !sign.isSign "::" || second.kind ≠ .identifier then refuse "6.10.2" 9
          number "0" rest
        | _ => refuse "6.10.2" 9
      | _ => operators fuel inFile rest (token :: found) canAsk

/-- How many elements of a resource are taken: all, or as many as the parameter `limit` says (C23 6.10.4.2p3/1, 6.10.4.2p3/2, 6.10.4.2p4/1 to 6.10.4.2p4/4, 6.10.4.1p1/1 to 6.10.4.1p1/3, 6.10.4.1p1/5, 6.10.4.1p1/6). -/
def limited (fuel : Nat) (inFile : Place.InFile) (parameters : List (String × Option (List Token))) (count : Nat) : Preprocess Nat := do
  match fuel, parameters.lookup "limit" with
  | fuel + 1, some (some tokens) =>
    let limit ← conditionOf fuel inFile tokens false
    if limit < 0 then refuse "6.10.4.2" 1
    return min count limit.toNat
  | _, _ => return count

end

/-! ## The other directives -/

/-- White space between the tokens of a directive is a space or a tab, and nothing else. What the last phase has put there, or a comment, is as good (C23 6.10.1p8, 6.10.5.1p5, 6.10.5.1p6). -/
def parametersOf (fuel : Nat) (tokens : List Token) (found : List String) : Except Stop (List String × Bool × List Token) := do
  match fuel, tokens with
  | 0, _ | _, [] => refuse "6.10.1" 1
  | fuel + 1, token :: rest =>
    if token.isSign "..." then
      match rest with
      | close :: body => if close.isSign ")" then return (found.reverse, true, body) else refuse "6.10.1" 1
      | [] => refuse "6.10.1" 1
    if token.kind ≠ .identifier then refuse "6.10.1" 1
    if found.contains token.text then refuse "6.10.5.1" 6
    if ["__VA_ARGS__", "__VA_OPT__"].contains token.text then refuse "6.10.5.1" 5
    match rest with
    | sign :: rest =>
      if sign.isSign ")" then return ((token.text :: found).reverse, false, rest)
      if sign.isSign "," then parametersOf fuel rest (token.text :: found) else refuse "6.10.1" 1
    | [] => refuse "6.10.1" 1

/-- Names that no directive can define or make undefined (C23 6.10.10.1p2/1, 6.4.3.1p9). -/
def isReservedForMacros (name : String) : Bool :=
  ["defined", "__has_c_attribute", "__has_include", "__has_embed", "__DATE__", "__FILE__", "__LINE__", "__STDC__", "__STDC_EMBED_NOT_FOUND__", "__STDC_EMBED_FOUND__", "__STDC_EMBED_EMPTY__",
    "__STDC_HOSTED__", "__STDC_UTF_16__", "__STDC_UTF_32__", "__STDC_VERSION__", "__TIME__"].contains name

/-- Whether this is a header of ours. -/
def Place.InFile.isOurs (own : Place.InFile) : Bool := own.name.startsWith "<"

/-- A name that is reserved for any use, or that of a standard attribute, is no macro of a program, and isn't made undefined either (C23 6.4.3.1p9). The text itself asks for some: those by which a program wants what an annex has; and an implementation can say of others that a program defines them. -/
def checkMacroName (name : String) : Preprocess Unit := do
  let translation := (← read).1.translation
  let isWanted := name.startsWith "__STDC_WANT_" || translation.definable.contains name
  if standardAttributes.contains name || (isReservedForAll name && !isWanted && !translation.allowsReserved) then note "6.4.3.1" 9

/-- Two replacement lists are the same when they have the same tokens, with white space at the same places (C23 6.10.5.1p1). -/
def isSameBody (a b : List Token) : Bool :=
  a.length = b.length && (a.zip b).zipIdx.all fun ((x, y), at_) => x.kind = y.kind && x.spelled = y.spelled && (at_ = 0 || x.hasSpace = y.hasSpace)

/-- The parameters of a macro, whether `...` is among them, and its replacement list. It is like a function when the parenthesis stands right behind its name (C23 6.10.1p1, 6.10.5.1p10/1 to 6.10.5.1p10/6, 6.10.5.1p3). -/
def headOf (rest : List Token) : Except Stop (Option (List String) × Bool × List Token) := do
  match rest with
  | [] => return (none, false, [])
  | first :: inside =>
    if !(first.isSign "(" && !first.hasSpace) then
      if !first.hasSpace then refuse "6.10.5.1" 3
      return (none, false, rest)
    match inside with
    | [] => refuse "6.10.1" 1
    | close :: body =>
      if close.isSign ")" then return (some [], false, body)
      let (names, isVariadic, body) ← parametersOf rest.length inside []
      return (some names, isVariadic, body)

/-- `#define` with what stands behind it (C23 6.10.5.1, 6.10.5.1p2/1, 6.10.5.1p2/2, 6.10.5.1p7/1 to 6.10.5.1p7/3, 6.10.5.1p9/1 to 6.10.5.1p9/3, K.3.1.2p1, 6.10.5.1p5, 6.10.5.3p1, 6.10.5.4p1). -/
def define (inFile : Place.InFile) (tokens : List Token) : Preprocess Unit := do
  let name :: rest := tokens | refuse "6.10.1" 1
  if name.kind ≠ .identifier then refuse "6.10.1" 1
  if isReservedForMacros name.text then note "6.10.10.1" 2
  let isOurs := inFile.isOurs
  if !isOurs then
    checkMacroName name.text
    -- C23 6.4.3.1p9: what a header has brought. Three macros of <complex.h> can be defined again (C23 7.3.1p8, G.6.1p1/9).
    if (← get).reserved.contains name.text && !["complex", "imaginary", "I"].contains name.text then note "6.4.3.1" 9
    if (keyword? name.text).isSome then modify fun state => { state with keywordMacros := name.text :: state.keywordMacros }
  else modify fun state => { state with reserved := state.reserved.insert name.text }
  if ["__VA_ARGS__", "__VA_OPT__"].contains name.text then refuse "6.10.5.1" 5
  let (parameters, isVariadic, body) ← (headOf rest : Except Stop _)
  -- C23 6.4.3.1p8: a parameter has a name that the program gives it, too.
  if !isOurs && !(← read).1.translation.allowsReserved && (parameters.getD []).any isReservedForAll then note "6.4.3.1" 8
  -- The tokens of the list get the place of each invocation (C23 6.10.6p3/5).
  let body := body.map fun own => { own with file := "", line := 0 }
  if !isVariadic && body.any fun own => own.kind = .identifier && (own.text = "__VA_ARGS__" || own.text = "__VA_OPT__") then refuse "6.10.5.1" 5
  if (body.head?.map (·.isSign "##")).getD false || (body.getLast?.map (·.isSign "##")).getD false then refuse "6.10.5.4" 1
  if let some names := parameters then
    let known := names ++ (if isVariadic then ["__VA_ARGS__", "__VA_OPT__"] else [])
    for (own, next) in body.zip (body.tail.map some ++ [none]) do
      if own.isSign "#" && !((next.map fun next => next.kind = .identifier && known.contains next.text).getD false) then refuse "6.10.5.3" 1
  let own : Macro := { parameters, isVariadic, body, isOurs }
  if let some before := (← get).macros[name.text]? then
    if before.parameters ≠ parameters || before.isVariadic ≠ isVariadic || !isSameBody before.body body then refuse "6.10.5.1" 2
  modify fun state => { state with macros := state.macros.insert name.text own, usesLine := state.usesLine || body.any (·.text = "__LINE__") }

/-- `#line` with what stands behind it: the number of the next line, and the name of the file (C23 6.10.6p4/1 to 6.10.6p4/4, 6.10.6p5/1 to 6.10.6p5/3, 6.10.6p6/1 to 6.10.6p6/5, 6.10.6p1). -/
def lineOf (tokens : List Token) : Preprocess (Nat × Option String) := do
  let matches_ (tokens : List Token) : Option (Nat × Option Token) :=
    match tokens with
    | [number] => if isDigits number then some (valueOf 10 (number.text.toList.filterMap hexadecimalValue), none) else none
    | [number, name] => if isDigits number && name.kind = .string then some (valueOf 10 (number.text.toList.filterMap hexadecimalValue), some name) else none
    | _ => none
  let found ← match matches_ tokens with
    | some own => pure own
    | none => match matches_ (← expand true tokens) with
      | some own => pure own
      | none => undefined "6.10.6" 6
  let (number, name) := found
  if number = 0 ∨ 2147483647 < number then note "6.10.6" 4
  match name with
  | some name =>
    if !name.text.startsWith "\"" then refuse "6.10.6" 1
    return (number, some (insideOf name.text))
  | none => return (number, none)
where
  isDigits (token : Token) : Bool :=
    token.kind = .number && token.text.toList.all fun c => c.isDigit || c = '\''

/-- The pragmas of the standard, and what each can be set to (C23 6.10.8p2/1, 7.3.4p1/1, 7.3.4p1/2, 7.6.2p1/1, 7.6.2p1/2, 7.6.3p1/1 to 7.6.3p1/3, 7.6.3p3/1, 7.6.3p3/2, 7.6.4p1/1 to 7.6.4p1/4, 7.12.3p1/1, 7.12.3p1/2). -/
def standardPragmas : List (String × List String) :=
  let onOff := ["ON", "OFF", "DEFAULT"]
  let directions := ["DOWNWARD", "TONEAREST", "TONEARESTFROMZERO", "TOWARDZERO", "UPWARD", "DYNAMIC"]
  [("FP_CONTRACT", onOff), ("FENV_ACCESS", onOff), ("FENV_DEC_ROUND", directions.map ("FE_DEC_" ++ ·)), ("FENV_ROUND", directions.map ("FE_" ++ ·)), ("CX_LIMITED_RANGE", onOff)]

/-- `#pragma` with what stands behind it (C23 6.10.8, 6.10.8p1/1 to 6.10.8p1/3, 6.10.8p1/5). -/
def pragma (inFile : Place.InFile) (tokens : List Token) : Preprocess Unit := do
  match tokens with
  | first :: rest =>
    if first.text = "STDC" then
      match rest.map (·.text) with
      | [name, value] =>
        if (standardPragmas.lookup name).any (·.contains value) then modify fun state => { state with pragmas := state.pragmas ++ [(name, value)] }
        else note "6.10.8" 2
      | _ => note "6.10.8" 2
    else if tokens.map (·.text) = ["once"] then modify fun state => { state with once := inFile.name :: state.once }
    else
      let (profile, _) ← read
      if profile.translation.breaksAt (tokens.map (·.text)) then note "6.10.8" 1
  | [] => pure ()

/-- Every `_Pragma ( "…" )` among some tokens is executed where it stands, and goes (C23 6.10.11p1/1 to 6.10.11p1/5). -/
def unaryPragmas (inFile : Place.InFile) : List Token → Preprocess Unit
  | name :: open_ :: literal :: close :: rest => do
    if name.kind = .identifier && name.text = "_Pragma" then
      if !open_.isSign "(" || literal.kind ≠ .string || !close.isSign ")" then refuse "6.10.11" 1
      let text := literal.text.toList.dropWhile (· ≠ '"') |>.tail.dropLast
      let rec destringized : List Char → List Char
        | '\\' :: '"' :: rest => '"' :: destringized rest
        | '\\' :: '\\' :: rest => '\\' :: destringized rest
        | c :: rest => c :: destringized rest
        | [] => []
      let characters := (destringized text).toArray
      let (profile, _) ← read
      let own ← (tokensOf profile ⟨literal.file, characters, Array.replicate characters.size literal.line⟩ : Except Stop (List Token))
      pragma inFile (own.filter (·.kind ≠ .newLine))
      unaryPragmas inFile rest
    else
      put name
      unaryPragmas inFile (open_ :: literal :: close :: rest)
  | name :: rest => do
    if name.kind = .identifier && name.text = "_Pragma" then refuse "6.10.11" 1
    put name
    unaryPragmas inFile rest
  | [] => pure ()
where
  put (token : Token) : Preprocess Unit :=
    modify fun state => { state with tokens := { token with pragmas := token.pragmas ++ state.pragmas } :: state.tokens, pragmas := [] }

/-- The tokens of text lines, which are replaced together: an invocation can go over several lines (C23 6.10.5.1p10/9, 6.10.5.5p3). -/
def flush (inFile : Place.InFile) (isEnd : Bool) (pending : List Token) : Preprocess Unit := do
  if !pending.isEmpty then
    unaryPragmas inFile (← expand isEnd pending.reverse)

/-- The numbers of a resource with commas between them, and what its parameters put around them (C23 6.10.4.1p7/1 to 6.10.4.1p7/5, 6.10.4.3p2, 6.10.4.4p2, 6.10.4.5p2/1, 6.10.4.5p2/2, 6.10.4.1p5, 6.10.4.1p6/2 to 6.10.4.1p6/4, 6.10.4.1p10/2
to 6.10.4.1p10/7, 6.10.4.3p3, 6.10.4.4p3). -/
def embedded (like : Token) (parameters : List (String × Option (List Token))) (data : List UInt8) : List Token :=
  let of (name : String) : List Token := ((parameters.lookup name).bind id).getD []
  if data.isEmpty then of "if_empty"
  else
    let numbers := data.zipIdx.flatMap fun (byte, at_) =>
      let own : Token := { like with kind := .number, text := toString byte.toNat, hasSpace := true }
      if at_ = 0 then [own] else [{ like with kind := .punctuator, text := ",", hasSpace := false }, own]
    of "prefix" ++ numbers ++ of "suffix"

/-- A file as its lines, without the white space at their ends (C23 6.10.1p2/1 to 6.10.1p2/3). -/
def linesOf (tokens : List Token) : List (List Token) :=
  let closed (current : List Token) (stop : Nat) : List Token := match current with
    | last :: rest => { last with more := stop - last.line } :: rest
    | [] => []
  let (lines, last) := tokens.foldl (fun (lines, current) token => if token.kind = .newLine then ((closed current token.line).reverse :: lines, []) else (lines, token :: current)) (([] : List (List Token)), [])
  (if last.isEmpty then lines else last.reverse :: lines).reverse

mutual

/-- The lines of a file one behind the other. `pending` are the tokens of text lines that wait for their macros, the last one first (C23 4p4, 5.2.1.2p1/11, 5.2.1.2p1/14, 6.10.1p3/1, 6.10.1p3/2, 6.10.1p7, 6.10.1p11, 6.10.2p12/1 to
6.10.2p12/3, 6.10.2p16/1 to 6.10.2p16/4, 6.10.2p17/1 to 6.10.2p17/4, 6.10.5.1p8, 6.10.5.6p2/2 to 6.10.5.6p2/4, 6.10.7p1/1 to 6.10.7p1/3, 6.10.9p1/1 to 6.10.9p1/3, 7.1.4p1/7, 6.10.1p13, 6.10.4.1p3). -/
def process (fuel : Nat) (inFile : Place.InFile) (lines : List (List Token)) (conditions : List Condition) (pending : List Token) : Preprocess Unit := do
  match fuel, lines with
  | 0, _ => unsupported "5.3.5.2" 1
  | _, [] =>
    flush inFile true pending
    -- Each condition has its `#endif` in the same file (C23 6.10.1p1).
    if !conditions.isEmpty then refuse "6.10.1" 1
  | fuel + 1, line :: rest =>
    let isActive := conditions.all (·.isActive)
    let line := line.map fun own => { own with line := (own.line + inFile.offset).toNat, file := inFile.presumed }
    match line with
    | [] => process fuel inFile rest conditions pending
    | sharp :: directive =>
      if !sharp.isSign "#" then
        -- White space in front of the first token of a line is the end of the one before.
        process fuel inFile rest conditions (if isActive then directive.reverse ++ { sharp with hasSpace := true } :: pending else pending)
      else
        if isActive then flush inFile false pending
        -- C23 6.10.1p8, where phase 3 hasn't made a space of it (C23 5.2.1.2p1/10).
        if isActive && (← read).1.characters.keepsWhiteSpace && line.any (·.hasOddSpace) then refuse "6.10.1" 8
        let goOn (conditions : List Condition) : Preprocess Unit := process fuel inFile rest conditions []
        match directive with
        -- `#` alone has no effect (C23 6.10.9p1).
        | [] => goOn conditions
        | name :: tokens =>
          let asksFor (isWanted : Bool) : Preprocess Bool := do
            match tokens with
            | [own] => if own.kind = .identifier then return (← isDefined own.text) = isWanted else refuse "6.10.1" 1
            | _ => refuse "6.10.1" 1
          let condition := conditionOf (tokens.length + 64) inFile tokens true
          let open_ (holds : Preprocess Bool) : Preprocess Unit := do
            let isActive ← if isActive then holds else pure false
            goOn ({ isActive, isDone := isActive || !conditions.all (·.isActive) } :: conditions)
          let other (holds : Preprocess Bool) (isElse : Bool) : Preprocess Unit := do
            match conditions with
            | own :: outer =>
              if own.hasElse then refuse "6.10.1" 1
              let isActive ← if own.isDone then pure false else holds
              goOn ({ isActive, isDone := own.isDone || isActive, hasElse := isElse } :: outer)
            | [] => refuse "6.10.1" 1
          match name.text with
          -- C23 6.10.2p12, 6.10.2p16, 6.10.2p17
          | "if" => open_ do return (← condition) ≠ 0
          | "ifdef" => open_ (asksFor true)
          | "ifndef" => open_ (asksFor false)
          | "elif" => other (do return (← condition) ≠ 0) false
          | "elifdef" => other (asksFor true) false
          | "elifndef" => other (asksFor false) false
          | "else" =>
            if isActive && !tokens.isEmpty then refuse "6.10.1" 1
            other (pure true) true
          | "endif" =>
            match conditions with
            | _ :: outer =>
              if outer.all (·.isActive) && !tokens.isEmpty then refuse "6.10.1" 1
              goOn outer
            | [] => refuse "6.10.1" 1
          | own =>
            if !isActive then goOn conditions
            else
              match own with
              | "define" => define inFile tokens
              | "undef" =>
                match tokens with
                | [name] =>
                  if name.kind ≠ .identifier then refuse "6.10.1" 1
                  if isReservedForMacros name.text then note "6.10.10.1" 2
                  if !inFile.isOurs then checkMacroName name.text
                  modify fun state => { state with macros := state.macros.erase name.text, keywordMacros := state.keywordMacros.erase name.text }
                  -- From here on the name is for the function itself, and for no macro (C23 7.1.4p1/7): that matters where a pragma counts for the macro alone.
                  if !inFile.isOurs && Headers.isRoundedByPragma name.text then modify fun state => { state with pragmas := state.pragmas ++ [("#undef", name.text)] }
                | _ => refuse "6.10.1" 1
              | "include" => include_ fuel inFile tokens
              | "embed" =>
                let some (name, isQuoted, parameters) ← resolvedName tokens | undefined "6.10.4.1" 11
                let parameters ← embedParameters parameters.length parameters []
                if !(← (areKnown parameters : Except Stop Bool)) then refuse "6.10.1" 9
                let some (_, data) ← search inFile.name name isQuoted | refuse "6.10.4.1" 3
                let count ← limited (tokens.length + 64) inFile parameters data.length
                unaryPragmas inFile (embedded sharp parameters (data.take count))
              | "line" => pure ()
              -- C23 4p4/1
              | "error" => refuse "4" 4
              | "warning" =>
                let text := " ".intercalate (tokens.map (·.text))
                modify fun state => { state with messages := text :: state.messages }
              | "pragma" => pragma inFile tokens
              | _ => note "6.10.1" 13
              if own = "line" then
                let (number, presumed) ← lineOf tokens
                -- The line behind the last one that the directive stands on, whichever of these it has itself (C23 6.10.6p3/2, 6.10.6p4).
                let own := ((line.getLast?.map fun own => own.line + own.more).getD 0) - inFile.offset + 1
                process fuel { inFile with offset := number - own, presumed := presumed.getD inFile.presumed } rest conditions []
              else goOn conditions

/-- `#include` with what stands behind it: the whole header or file in its place (C23 6.10.3, 5.2.1.2p1/13, 7.1.2p5/1, 7.1.2p5/3, 6.10.3p1). -/
def include_ (fuel : Nat) (inFile : Place.InFile) (tokens : List Token) : Preprocess Unit := do
  match fuel with
  | 0 => unsupported "5.3.5.2" 1
  | fuel + 1 =>
    let some (name, isQuoted, []) ← resolvedName tokens | undefined "6.10.3" 4
    let some (place, bytes) ← search inFile.name name isQuoted | refuse "6.10.3" 1
    let (profile, _) ← read
    if profile.translation.depth ≤ inFile.depth then unsupported "6.10.3" 6
    if place.startsWith "<" then
      -- C23 7.1.2p4/1
      if (← read).2.isForeign place then note "7.1.2" 4
      -- C23 7.1.2p5/4
      if !(← get).keywordMacros.isEmpty then note "7.1.2" 5
      -- Whether this is outside of every declaration is known when those are read (C23 7.1.2p5/2).
      if !inFile.isOurs then modify fun state => { state with pragmas := state.pragmas ++ [("#include", name)] }
    if !(← get).once.contains place then
      let tokens ← (sourceOf profile place bytes >>= tokensOf profile : Except Stop (List Token))
      if tokens.any (·.text = "__LINE__") then modify fun state => { state with usesLine := true }
      if place.startsWith "<" then
        let declared := (linesOf tokens).filter fun line => !(line.head?.any (·.isSign "#"))
        modify fun state => { state with reserved := (namesOfHeader declared.flatten ++ Headers.namesBehind profile name).foldl (·.insert ·) state.reserved }
      process fuel { name := place, presumed := place, depth := inFile.depth + 1 } (linesOf tokens) [] []

end

/-- The macros that are there from the beginning (C23 6.10.10.2p1/1 to 6.10.10.2p1/3, 6.10.10.2p1/6 to 6.10.10.2p1/13, 6.10.10.3p1/1 to 6.10.10.3p1/6, 6.10.10.4p1/1 to 6.10.10.4p1/15, 6.10.10.1p1, 6.10.10.1p3, 6.10.10.4p3), as the lines of
a file that define them. -/
def predefined (profile : Profile) (surroundings : Surroundings) : List (String × String) :=
  let when_ (holds : Bool) (name value : String) : List (String × String) := if holds then [(name, value)] else []
  let (floating, translation) := (profile.floating, profile.translation)
  [("__DATE__", quoted (surroundings.date.getD translation.unknownDate)), ("__TIME__", quoted (surroundings.time.getD translation.unknownTime)), ("__STDC__", "1"),
    ("__STDC_EMBED_NOT_FOUND__", "0"), ("__STDC_EMBED_FOUND__", "1"), ("__STDC_EMBED_EMPTY__", "2"), ("__STDC_HOSTED__", if translation.isHosted then "1" else "0"), ("__STDC_UTF_16__", "1"),
    ("__STDC_UTF_32__", "1"), ("__STDC_VERSION__", "202311L")]
  ++ when_ floating.isIec60559 "__STDC_IEC_60559_BFP__" "202311L" ++ when_ floating.isIec60559 "__STDC_IEC_559__" "1" ++ when_ floating.hasDecimal "__STDC_IEC_60559_DFP__" "202311L"
  ++ when_ floating.hasAnnexH "__STDC_IEC_60559_TYPES__" "202311L" ++ when_ (floating.hasComplex && floating.isComplexIec60559) "__STDC_IEC_60559_COMPLEX__" "202311L" ++ when_ (floating.hasComplex && floating.isComplexIec60559) "__STDC_IEC_559_COMPLEX__" "1"
  ++ when_ (!translation.hasAtomics) "__STDC_NO_ATOMICS__" "1" ++ when_ (!floating.hasComplex) "__STDC_NO_COMPLEX__" "1" ++ when_ (!translation.hasThreads) "__STDC_NO_THREADS__" "1"
  ++ when_ (!translation.hasVariableLength) "__STDC_NO_VLA__" "1"
  ++ when_ profile.library.hasBounds "__STDC_LIB_EXT1__" "202311L" ++ when_ translation.isAnalyzable "__STDC_ANALYZABLE__" "1"
  ++ translation.macros

/-- Phases 1 to 4 for a source file, with everything that it includes: the preprocessing tokens that are left, what `#warning` has said, and what had no meaning on the way (C23 5.2.1.1p1/3). -/
def preprocess (profile : Profile) (surroundings : Surroundings) (file : String) : Open (List Token × List String × Option Stop) := do
  let some bytes := surroundings.contents file | unsupported "5.2.1.1" 1
  let tokens ← (sourceOf profile file bytes >>= tokensOf profile : Except Stop (List Token))
  let start : Preprocess Unit := do
    for (name, value) in predefined profile surroundings do
      let characters := value.toList.toArray
      let body ← (tokensOf profile ⟨"", characters, Array.replicate characters.size 0⟩ : Except Stop (List Token))
      modify fun state => { state with macros := state.macros.insert name { body } }
    process (2 ^ 30) { name := file, presumed := file } (linesOf tokens) [] []
  let ((), state) ← (start.run (profile, surroundings)).run { usesLine := tokens.any (·.text = "__LINE__") }
  return (state.tokens.reverse, state.messages.reverse, state.noted)

end IsoC
