import IsoC.Translate.Initializers
import IsoC.Translate.Types

/-!
# Declarations

C23 6.7 and 6.9: which objects, functions and types a declaration declares, with which linkage and storage duration, and what happens when it is reached.
-/

namespace IsoC

open Grammar (Rule)

namespace Translate

/-! ## Pragmas -/

/-- The pragmas of the standard in front of a token, which hold from there on (C23 7.3.4p2/3, 7.3.4p2/4, 7.3.4p2/7, 7.6.2p2/3, 7.6.3p2/3, 7.6.4p2, 7.12.3p2/3). -/
def applyPragmas (at_ : Nat) (isExternal : Bool) : Translate Unit := do
  let token ← tokenAt at_
  -- C23 7.1.2p5/2
  if !isExternal && token.pragmas.any (·.1 = "#include") then note "7.1.2" 5
  let floating := (← profile).floating
  for (name, value) in token.pragmas do
    if name = "#include" then modify fun state => { state with headers := value :: state.headers }
    -- C23 7.6.3p3/1, 7.6.3p3/2: only a direction that there is.
    if name = "FENV_ROUND" && value = "FE_TONEARESTFROMZERO" && !floating.hasTiesAway then note "7.6.3" 3
    let isOn (byDefault : Bool) : Bool := if value = "DEFAULT" then byDefault else value = "ON"
    let direction : Option Floating.Direction :=
      let own := if value.startsWith "FE_DEC_" then (value.drop 7).toString else (value.drop 3).toString
      match own with
      | "DOWNWARD" => some .downward
      | "TONEAREST" => some .toNearest
      | "TONEARESTFROMZERO" => some .toNearestFromZero
      | "TOWARDZERO" => some .towardZero
      | "UPWARD" => some .upward
      | _ => none
    modify fun state => { state with
      pragmas := match name with
        | "FP_CONTRACT" => { state.pragmas with contracts := isOn floating.isContractOn }
        | "FENV_ACCESS" => { state.pragmas with accesses := isOn floating.isAccessOn }
        | "FENV_ROUND" => { state.pragmas with rounding := direction, decimalRounding := if floating.sharesDirection then direction else state.pragmas.decimalRounding }
        | "FENV_DEC_ROUND" => { state.pragmas with decimalRounding := direction, rounding := if floating.sharesDirection then direction else state.pragmas.rounding }
        | "CX_LIMITED_RANGE" => { state.pragmas with limitsRange := isOn false }
        | _ => state.pragmas }
  if !token.pragmas.isEmpty then modify fun state => { state with applied := at_ :: state.applied }

/-- A pragma in any other place has no meaning (C23 7.3.4p2/6, 7.6.2p2/2, 7.6.2p2/6, 7.6.3p2/2, 7.6.3p2/5, 7.12.3p2/2, 7.12.3p2/5). -/
def checkPragmas : Translate Unit := do
  let applied := (← get).applied
  for (token, at_) in (← read).tokens.zipIdx do
    if let some (name, _) := (token.pragmas.filter (·.1 ≠ "#undef")).head? then
      if !applied.contains at_ then
        modify fun state => { state with here := at_ }
        match name with
        | "FP_CONTRACT" => note "7.12.3" 2
        | "FENV_ACCESS" => note "7.6.2" 2
        | "FENV_ROUND" => note "7.6.3" 2
        | "FENV_DEC_ROUND" => note "7.6.4" 2
        | "#include" => note "7.1.2" 5
        | _ => note "7.3.4" 2

/-! ## Linkage -/

/-- The declaration of an identifier with linkage joins the others of the same one (C23 6.2.2p2/2). `isHere` is whether another one can be seen in the same scope, where a type that isn't compatible breaks a constraint (C23 6.7.1p5);
elsewhere it is undefined (C23 6.2.7p2), which is said at the end: a constraint that is broken somewhere comes first (C23 5.2.1.3p1/1). The result is the type that it has from now on (C23 6.2.7p5, 6.2.2p1/1, 6.2.5p27/2). -/
def joinType (name : String) (type : Ty) (linkage : Linkage) (isHere : Bool) : Translate (Option Declared × Ty) := do
  match (← get).linked[name]? with
  | none => return (none, type)
  | some before =>
    if before.linkage ≠ linkage then
      -- C23 7.1.2p8
      if linkage = .internal && (Headers.functionNamed (← profile) name).isSome then note "7.1.2" 8
      -- C23 6.2.2p7
      note "6.2.2" 7
    if ← compatible before.type type then return (some before, compositeOf (← profile) (← tags) before.type type)
    if isHere then refuse "6.7.1" 5
    modify fun state => { state with mismatched := (state.here, before.entity) :: state.mismatched }
    return (some before, type)

/-- The linkage of an identifier that is declared with `extern`, or as if it were (C23 6.2.2p4/1, 6.2.2p4/2). -/
def externLinkage (name : String) : Translate Linkage := do
  match ← lookup name with
  | some before => return if before.linkage = .none then .external else before.linkage
  | none => return .external

/-- A name of this scope that is there already for something else (C23 6.7.1p4/1, 6.7.1p4/3). -/
def checkFree (name : String) (isLinked : Bool) : Translate Unit := do
  if let some before ← lookupHere name then
    if !isLinked || before.linkage = .none then refuse "6.7.1" 4

/-- Remembers that a name with a variably modified type is in scope from here on, for the jumps (C23 6.8.7.2p1/2). -/
def rememberModified (type : Ty) : Translate Unit := do
  if type.isVariablyModified && (← get).body.isSome then
    modifyBody fun body => { body with modified := body.nextModified :: body.modified, nextModified := body.nextModified + 1 }

/-- A function with its name and its type (C23 6.2.2p5, 6.7.5p7, 6.7.13.7p3/1). -/
def declareFunction (name : String) (type : Ty) (linkage : Linkage) (own : Specifiers) (isNoReturn : Bool) : Translate Nat := do
  let here ← lookupHere name
  checkFree name true
  let (before, type) ← joinType name type linkage here.isSome
  let isApart ← if linkage ≠ .external || before.isSome || (← isOurs) then pure false else
    checkMacroOnly name
    match Headers.functionNamed (← profile) name with
    | none => pure false
    -- C23 7.1.4p2: without its header a function can only be declared where its type needs nothing of that.
    | some own => match own.type.type? false with
      | some known => pure !(← compatible known type)
      | none => note "7.1.4" 2; pure false
  let isFile ← isFileScope
  let isInline := own.isInline && !own.storage.contains "extern"
  let number ← match before with
    | some { entity := .function number, .. } => pure number
    | some _ => refuse "6.7.1" 5
    | none =>
      let number := (← get).functions.size
      let line := (← tokenAt (← get).here).line
      modify fun state => { state with functions := state.functions.push { name, type, linkage, line } }
      pure number
  -- C23 6.7.13.7p3/1: that is a rule for the attribute, and none for the specifier.
  if isNoReturn && before.isSome && !(((← get).functions[number]?).map (·.isNoReturn)).getD false then note "6.7.13.7" 3
  let declared : Declared := { entity := .function number, type, linkage }
  if isApart then modify fun state => { state with mismatched := (state.here, .function number) :: state.mismatched }
  modify fun state => { state with
    functions := state.functions.modify number fun function => { function with type, isNoReturn := function.isNoReturn || isNoReturn, hasSpecifier := function.hasSpecifier || own.isNoReturn, isInline := function.isInline || own.isInline }
    linked := state.linked.insert name declared
    external := if isFile && !isInline then state.external.insert number else state.external }
  bind name declared
  return number

/-- An object with linkage, or the one that other declarations have made already (C23 6.2.2p1). -/
def declareObject (name : String) (type : Ty) (linkage : Linkage) (own : Specifiers) : Translate Nat := do
  let here ← lookupHere name
  checkFree name true
  let (before, type) ← joinType name type linkage here.isSome
  let isThread := own.storage.contains "thread_local"
  -- C23 7.1.3p1/7
  if linkage = .external && before.isNone && (name = "errno" || (Headers.functionNamed (← profile) name).isSome) then note "6.4.3.1" 8
  if linkage = .external && before.isNone then checkMacroOnly name
  let number ← match before with
    | some { entity := .object (.static number) _, .. } =>
      -- C23 6.7.2p3/2
      if ((← get).objects[number]?.map (·.isThread)) ≠ some isThread then refuse "6.7.2" 3
      pure number
    | some _ => refuse "6.7.1" 5
    | none =>
      let line := (← tokenAt (← get).here).line
      newStatic { name, type, linkage, isThread, isDefined := false, line, isConstexpr := own.storage.contains "constexpr" }
  let declared : Declared := { entity := .object (.static number) none, type, linkage }
  modify fun state => { state with
    objects := state.objects.modify number fun object => { object with type, alignment := (own.alignment.map fun n => max n (object.alignment.getD 0)) <|> object.alignment }
    linked := state.linked.insert name declared }
  bind name declared
  return number

/-! ## Specifiers of a declaration -/

/-- Which storage-class specifiers can stand together (C23 6.7.2p2/1 to 6.7.2p2/4, 6.7.2p3/1, 6.7.2p4, 6.9.1p2/1, 6.9.1p2/2). -/
def checkStorage (storage : List String) (isInferred : Bool) : Translate Unit := do
  let has (word : String) : Bool := storage.contains word
  if storage.eraseDups.length ≠ storage.length then refuse "6.7.2" 2
  let rest := storage.filter (· ≠ "auto")
  if has "auto" && has "typedef" then refuse "6.7.2" 2
  let isAllowed := match rest with
    | [] | [_] => true
    | [a, b] =>
      let both (x y : String) : Bool := (a = x && b = y) || (a = y && b = x)
      both "thread_local" "static" || both "thread_local" "extern" || both "constexpr" "register" || both "constexpr" "static"
    | _ => false
  if !isAllowed then refuse "6.7.2" 2
  let isFile ← isFileScope
  if has "thread_local" && !isFile && !has "static" && !has "extern" then refuse "6.7.2" 3
  -- C23 6.7.2p4/1: `auto` alone is for automatic objects in a block, and with others, or at file scope, for a type that is inferred.
  if has "auto" && !isInferred && (isFile || !rest.isEmpty) then refuse "6.7.2" 4
  -- C23 6.9.1p2
  if isFile && has "register" then refuse "6.9.1" 2

/-- The alignment that a declaration asks for (C23 6.7.6p3 to 6.7.6p5). -/
def checkAlignment (own : Specifiers) (type : Ty) : Translate Unit := do
  -- C23 6.7.6p4
  if (← isComplete type) && !type.isVariableLength then
    if (← profile).storage.greatestExtended < (← extent type).alignment then refuse "6.7.6" 4
  if let some wanted := own.alignment then
    if wanted ≠ 0 && (← isComplete type) && !type.isVariableLength then
      if wanted < (← extent type).alignment then refuse "6.7.6" 5

/-! ## One declarator -/

/-- A `typedef` name (C23 6.7.9, 6.7.1p6/6, 6.7.9p3/1, 6.7.9p3/3 to 6.7.9p3/6, 6.7.9p2). -/
def declareTypedef (name : String) (type : Ty) (own : Specifiers) : Translate Unit := do
  if own.alignment.isSome then refuse "6.7.6" 2
  if own.isInline || own.isNoReturn then refuse "6.7.5" 2
  let isFile ← isFileScope
  if type.isVariablyModified && isFile then refuse "6.7.9" 2
  if let some before ← lookupHere name then
    match before.entity with
    -- C23 6.7.1p4/2
    | .typedef => if before.type ≠ type || type.isVariablyModified then refuse "6.7.1" 4
    | _ => refuse "6.7.1" 4
  rememberModified type
  bind name { entity := .typedef, type }

/-- What an object that exists as long as the program is initialized with: constant expressions only (C23 6.7.11p5). -/
def giveStatic (number : Nat) (initial : Initial) : Translate Unit := do
  requireConstant initial
  let value : Expr := .node (.initialize (.static number) initial.type initial.parts) (initial.values.map (·.expr.early))
  modify fun state => { state with objects := state.objects.modify number fun object => { object with type := initial.type, initializer := some value, isDefined := true, isTentative := false } }

/-- The type of an object from its initializer (C23 6.7.10p2/1 to 6.7.10p2/3). Until then its name can't be used, and hides the others (C23 6.2.1p7/3, 6.7.1p12/1, 6.7.3.1p6/2, 6.7.10p1). -/
def inferred (parts : Parts) (own : Specifiers) (declarator : Tree Rule) (initializer : Option (Tree Rule)) : Translate (Declarator × Typed) := do
  if !own.storage.contains "auto" then refuse "6.7.10" 1
  let made ← parts.declarator .ordinary .void declarator
  let some name := made.name | undefined "6.7.10" 2
  match initializer with
  | some (.node .initializer 0 [value]) =>
    -- Another form of declarator is up to the implementation: one that takes pointers finds the type that the pointers are to (C23 6.7.10p2/4, J.3.13p1/2).
    let depth := pointersIn deepest made.type
    if !made.isPlain && !((← profile).translation.infersDerived && depth.isSome) then refuse "6.7.10" 2
    if (← lookupHere name).isSome && !(← isFileScope) then refuse "6.7.1" 4
    let before ← lookupHere name
    bind name { entity := .typedef, type := .void, isComplete := false }
    let value ← valueOf (← parts.expression value)
    if value.type.isVoid then undefined "6.7.10" 2
    restore name before
    let some type := referencedBy (depth.getD 0) value.type | refuse "6.7.10" 2
    let type ← qualifiedType type own.qualifiers own.isAtomic
    return ({ made with type := replaced deepest made.type type }, value)
  | _ => undefined "6.7.10" 2
where
  /-- How many pointers a declarator makes of the type that is inferred; none where it makes anything else. -/
  pointersIn : (fuel : Nat) → Ty → Option Nat
    | 0, _ => none
    | fuel + 1, type => match type.unqualified with
      | .void => some 0
      | .pointer to => (pointersIn fuel to).map (· + 1)
      | _ => none
  referencedBy : Nat → Ty → Option Ty
    | 0, type => some type
    | n + 1, type => type.referenced.bind (referencedBy n)
  /-- The declarator's type with the inferred one at its place. -/
  replaced (fuel : Nat) (type inner : Ty) : Ty :=
    match fuel, type with
    | fuel + 1, .qualified own type => .qualified own (replaced fuel type inner)
    | fuel + 1, .pointer to => .pointer (replaced fuel to inner)
    | _, _ => inner
  restore (name : String) (before : Option Declared) : Translate Unit := do
    match before with
    | some before => bind name before
    | none => modify fun state => match state.scopes with
      | scope :: rest => { state with scopes := { scope with names := scope.names.erase name } :: rest }
      | [] => state


/-- One declarator of a declaration with its initializer (C23 6.7.1p7/5, 6.2.2p3/2 to 6.2.2p3/4, 6.2.2p5/1, 6.2.2p5/2, 6.7.1p8/1, 6.7.2p5/3, 6.7.2p15/1, 6.7.2p15/2, 6.7.2p16/1, 6.7.7.3p2/2, 6.7.9p3/2, 6.9.3p1, 6.7.11p3), and what happens
when it is reached. -/
def declareOne (parts : Parts) (own : Specifiers) (attributes : List Attribute) (declarator : Tree Rule) (initializer : Option (Tree Rule)) : Translate (List Statement) := do
  visit declarator
  let has (word : String) : Bool := own.storage.contains word
  let isFile ← isFileScope
  let (made, known) ← match own.type with
    | some type => pure (← parts.declarator .ordinary type declarator, none)
    | none =>
      let (made, value) ← inferred parts own declarator initializer
      pure (made, some value)
  let some name := made.name | unsupported "6.7.7.1" 2
  let attributes := attributes ++ made.attributes
  let type := made.type
  let sizes ← takeSizes
  let front : List Statement := match lengthsOf sizes with
    | some lengths => [.expression lengths]
    | none => []
  if has "typedef" then
    checkAttributes .typedef attributes
    if initializer.isSome then refuse "6.7.11" 3
    declareTypedef name type own
    return front
  if type.isFunction then
    checkAttributes .function attributes
    if initializer.isSome then refuse "6.7.11" 4
    if own.alignment.isSome then refuse "6.7.6" 2
    if has "thread_local" then refuse "6.7.2" 4
    if has "constexpr" then refuse "6.7.2" 5
    if has "register" || has "auto" then (if isFile then refuse "6.9.1" 2 else note "6.7.2" 13)
    -- C23 6.7.2p13
    if !isFile && has "static" then note "6.7.2" 13
    -- C23 6.7.7.3p2/1
    if type.isVariablyModified && isFile then refuse "6.7.7.3" 2
    let linkage ← if has "static" then pure Linkage.internal else externLinkage name
    let isNoReturn := attributes.any fun own => own.prefix_.isNone && (own.name = "noreturn" || own.name = "_Noreturn")
    let _ ← declareFunction name type linkage own isNoReturn
    return front
  checkAttributes .object attributes
  -- C23 6.7.5p2
  if own.isInline || own.isNoReturn then refuse "6.7.5" 2
  if own.alignment.isSome && has "register" then refuse "6.7.6" 2
  checkAlignment own type
  let isLinked := isFile || has "extern"
  -- C23 6.7.7.3p2
  if type.isVariablyModified && isLinked then refuse "6.7.7.3" 2
  if type.isVariableLength && (has "static" || has "thread_local") then refuse "6.7.7.3" 2
  let isConstexpr := has "constexpr"
  let type := if isConstexpr then type.qualify { isConst := true } else type
  if isConstexpr && (initializer.isNone || has "extern") then refuse "6.7.2" 5
  let initial (type : Ty) : Translate (Option Initial) := do
    match initializer, known with
    | some _, some value => return some { type, parts := [{ offset := 0, type }], values := [value] }
    | some own, none => return some (← parts.initializer type own)
    | none, _ => return none
  let alignment := own.alignment.filter (· ≠ 0)
  if isLinked then
    let linkage ← if isFile && (has "static" || isConstexpr) then pure Linkage.internal
      else if has "extern" then externLinkage name
      else pure .external
    -- C23 6.7.11p6
    if !isFile && initializer.isSome then refuse "6.7.11" 6
    let number ← declareObject name type linkage { own with alignment }
    let isDefinition := initializer.isSome || !has "extern"
    modify fun state => { state with alignments := (number, alignment, isDefinition) :: state.alignments }
    let isDefined := ((← get).objects[number]?.map (·.isDefined)).getD false
    match ← initial type with
    | some initial =>
      -- C23 6.9.1p3, 6.9.1p5
      if isDefined then (if linkage = .internal then refuse "6.9.1" 3 else note "6.9.1" 5)
      giveStatic number initial
      let constant ← if isConstexpr then checkConstexpr type initial; constantOf initial else pure none
      let type := ((← get).objects[number]?.map (·.type)).getD type
      let declared : Declared := { entity := .object (.static number) constant, type := initial.type, linkage }
      modify fun state => { state with linked := state.linked.insert name { declared with entity := .object (.static number) none, type } }
      bind name declared
    | none =>
      if !has "extern" then
        if has "thread_local" then
          if isDefined then (if linkage = .internal then refuse "6.9.1" 3 else note "6.9.1" 5)
          modify fun state => { state with objects := state.objects.modify number ({ · with isDefined := true }) }
        else if !isDefined then
          -- C23 6.9.3p2, 6.9.3p3
          if linkage = .internal && !(← isComplete type) then note "6.9.3" 3
          modify fun state => { state with objects := state.objects.modify number ({ · with isTentative := true }) }
    return front
  checkFree name false
  if has "static" || has "thread_local" then
    let owner := ((← get).body).map (·.number)
    modifyBody fun body => { body with hasStatic := body.hasStatic || !type.qualifiers.isConst, isStateful := body.isStateful || !type.qualifiers.isConst || type.qualifiers.isVolatile }
    let number ← newStatic { name, type, owner, isConstexpr, alignment, isThread := has "thread_local", line := (← tokenAt (← get).here).line }
    bind name { entity := .object (.static number) none, type }
    match ← initial type with
    | some initial =>
      giveStatic number initial
      let constant ← if isConstexpr then checkConstexpr type initial; constantOf initial else pure none
      bind name { entity := .object (.static number) constant, type := initial.type }
    | none => if !(← isComplete type) then note "6.7.1" 8
    return front
  -- An object of each execution of the block (C23 6.2.4p5).
  let isRegister := has "register"
  let number ← newAutomatic { name, type, alignment }
  rememberModified type
  bind name { entity := .object (.automatic number) none, type, isRegister }
  match ← initial type with
  | some initial =>
    modifyBody fun body => { body with objects := body.objects.modify number ({ · with type := initial.type }) }
    let constant ← if isConstexpr then requireConstant initial; checkConstexpr type initial; constantOf initial else pure none
    bind name { entity := .object (.automatic number) constant, type := initial.type, isRegister }
    let initial := if isConstexpr then initial.settled else initial
    let value : Expr := .node (.initialize (.automatic number) initial.type initial.parts) (initial.values.map (·.expr))
    let more ← takeSizes
    return front ++ [.declare number, .expression (behindSizes more value)]
  | none =>
    -- C23 6.7.1p8
    if !(← isComplete type) then note "6.7.1" 8
    return front ++ [.declare number]

/-! ## Declarations -/

/-- C23 6.7.12, 6.7.12p3/1 to 6.7.12p3/3, 6.7.12p2 -/
def staticAssertion (parts : Parts) (condition : Tree Rule) : Translate Unit := do
  if (← integerValue (← parts.expression condition) "6.7.12" 3) = 0 then refuse "6.7.12" 2

/-- C23 6.7.1, 6.7.1p2/1 to 6.7.1p2/3, 6.7.1p7/3, 6.7.1p7/4 -/
def declarationOf (parts : Parts) (tree : Tree Rule) : Translate (List Statement) := do
  visit tree
  match tree with
  | .node .declaration 2 [.node _ _ (_ :: _ :: condition :: _)] | .node .staticAssertDeclaration _ (_ :: _ :: condition :: _) =>
    staticAssertion parts condition
    return []
  | .node .declaration 3 [.node _ _ [attributes, _]] =>
    -- C23 6.7.1p10
    checkAttributes .alone (← attributesOf attributes)
    return []
  | .node .declaration way children =>
    let (attributes, list, declarators) ← match way, children with
      | 0, [list, declarators, _] => pure ([], list, declarators)
      | _, [attributes, list, declarators, _] => pure (← attributesOf attributes, list, declarators)
      | _, _ => unsupported "6.7.1" 1
    let isAlone := match declarators with
      | .missing => true
      | _ => false
    let own ← parts.specifiers list isAlone
    if isAlone then
      -- C23 6.7.1p2
      if !own.declares then refuse "6.7.1" 2
      checkStorage own.storage false
      if own.alignment.isSome then refuse "6.7.6" 2
      if own.isInline || own.isNoReturn then refuse "6.7.5" 2
      let _ ← takeSizes
      return []
    checkStorage own.storage own.type.isNone
    -- More than one of them, where a type is inferred, is up to the implementation (C23 J.3.13p1/3).
    if own.type.isNone && 1 < (flattened declarators).length && !(← profile).translation.infersSeveral then refuse "6.7.10" 2
    let mut all : List Statement := []
    -- Lengths in the specifiers are evaluated once, in front of the declarators.
    if let some lengths := lengthsOf (← takeSizes) then all := [.expression lengths]
    for one in flattened declarators do
      match one with
      | .node .initDeclarator 0 [declarator] => all := all ++ (← declareOne parts own attributes declarator none)
      | .node .initDeclarator _ [declarator, _, initializer] => all := all ++ (← declareOne parts own attributes declarator (some initializer))
      | _ => unsupported "6.7.1" 1
    return all
  | _ => unsupported "6.7.1" 1
where
  flattened : Tree Rule → List (Tree Rule)
    | .node .initDeclaratorList 0 [one] => [one]
    | .node .initDeclaratorList _ [list, _, one] => flattened list ++ [one]
    | _ => []

end Translate

end IsoC
