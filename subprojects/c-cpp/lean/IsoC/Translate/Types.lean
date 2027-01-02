import IsoC.Translate.Parts

/-!
# Types as a program writes them

Specifiers and qualifiers (C23 6.7.3, 6.7.4), structures, unions and enumerations (C23 6.7.3.2 to 6.7.3.4), alignment (C23 6.7.6), attributes (C23 6.7.13), declarators (C23 6.7.7) and type names (C23 6.7.8).
-/

namespace IsoC

open Grammar (Rule)

namespace Translate

/-! ## Attributes -/

/-- What an attribute appertains to (C23 6.7.13.1p3/1). -/
inductive Target where
  | function
  | object
  | typedef
  | member
  | record (isDefinition : Bool)
  | enumeration (isDefinition : Bool)
  | enumerator
  | label
  | functionType
  /-- Another type, a statement or an expression, to which no attribute of the text can apply. -/
  | other
  /-- A declaration of its own (C23 6.7.1p1). -/
  | alone
deriving DecidableEq, Repr, Inhabited

/-- The attributes of a sequence of attribute specifiers, in their order (C23 6.7.13.2p3/1, 6.7.13.2p3/2). -/
def attributesOf (tree : Tree Rule) : Translate (List Attribute) := do
  let mut all : List Attribute := []
  for own in attributes tree do
    match own with
    | .node .attribute _ [token, clause] =>
      let arguments ← match clause with
        | .missing => pure none
        | clause =>
          let (start, stop) := clause.range
          pure (some ((← read).tokens.extract (start + 1) (stop - 1)).toList)
      match token with
      | .node .attributeToken 0 [name] => all := all ++ [{ prefix_ := none, name := withoutMarks (← textOf name), arguments }]
      | .node .attributeToken _ [.node .attributePrefixedToken _ [first, _, second]] => all := all ++ [{ prefix_ := some (← textOf first), name := ← textOf second, arguments }]
      | _ => pure ()
    | _ => pure ()
  return all
where
  attributes : Tree Rule → List (Tree Rule)
    | .node .attributeSpecifierSequence _ [before, one] => attributes before ++ attributes one
    | .node .attributeSpecifier _ [_, _, list, _, _] => attributes list
    | .node .attributeList 0 [one] => attributes one
    | .node .attributeList _ [list, _, one] => attributes list ++ attributes one
    | .node .attribute way children => [.node .attribute way children]
    | _ => []
  /-- C23 6.7.13.1p4: `__name__` is the same as `name`. -/
  withoutMarks (name : String) : String :=
    if name.startsWith "__" && name.endsWith "__" && 4 < name.length then ((name.drop 2).dropEnd 2).toString else name

/-- A function type with what the attributes say of it (C23 6.7.13.8.1p2/2). -/
def withProperty (type : Ty) (attributes : List Attribute) : Translate Ty := do
  let has (name : String) : Bool := attributes.any fun own => own.prefix_.isNone && own.name = name
  let property : Property := if has "unsequenced" then .unsequenced else if has "reproducible" then .reproducible else .none
  if property = .none then return type
  modify fun state => { state with hasProperties := true }
  match type with
  | .function result parameters isVariadic own => return .function result parameters isVariadic (own.join property)
  | other => return other

/-- Whether each attribute of the text can apply to what it stands at, with the arguments that it can have (C23 6.7.13.1p3/2, 6.7.13.2p2). One of an implementation has no meaning here, and is ignored (C23 6.7.13.1p2/3, 6.7.13.1p2/1,
6.7.13.1p2/2, 6.7.13.3p1/1 to 6.7.13.3p1/3, 6.7.13.4p1/1, 6.7.13.4p1/2, 6.7.13.5p2/1, 6.7.13.5p2/2, 6.7.13.6p1/1, 6.7.13.6p1/2, 6.7.13.7p1/1, 6.7.13.7p2/1, 6.7.13.7p2/2, 6.7.13.8.1p2/1, 6.7.13.8.1p2/3, 6.7.13.5p1). -/
def checkAttributes (target : Target) (attributes : List Attribute) : Translate Unit := do
  for own in attributes do
    if own.prefix_.isNone then
      let only (clause : String) (paragraph : Nat) (targets : List Target) : Translate Unit := do
        if !targets.contains target then refuse clause paragraph
      let none_ (clause : String) (paragraph : Nat) : Translate Unit := do
        if own.arguments.isSome then refuse clause paragraph
      let text (clause : String) (paragraph : Nat) : Translate Unit := do
        match own.arguments with
        | none => pure ()
        | some [one] => if one.category ≠ .string then refuse clause paragraph
        | some _ => refuse clause paragraph
      match own.name with
      | "nodiscard" => only "6.7.13.3" 1 [.function, .record true, .enumeration true]; text "6.7.13.3" 1
      | "maybe_unused" =>
        only "6.7.13.4" 1 [.record true, .record false, .typedef, .object, .member, .function, .enumeration true, .enumeration false, .enumerator, .label]
        none_ "6.7.13.4" 1
      | "deprecated" =>
        only "6.7.13.5" 1 [.record true, .record false, .typedef, .object, .member, .function, .enumeration true, .enumeration false, .enumerator]
        text "6.7.13.5" 2
      | "fallthrough" => only "6.7.13.6" 1 [.alone]; none_ "6.7.13.6" 1
      | "noreturn" | "_Noreturn" => only "6.7.13.7" 2 [.function]; none_ "6.7.13.7" 2
      | "reproducible" | "unsequenced" => only "6.7.13.8.1" 2 [.functionType]; none_ "6.7.13.8.1" 2
      | _ => refuse "6.7.13.2" 2

/-! ## Specifiers -/

/-- A type with qualifiers (C23 6.7.4.1). `_Atomic` comes first, whatever the order is in which they stand (C23 6.7.4.1p6/2, 6.7.4.1p10/2, 6.7.4.1p3). -/
def qualifiedType (type : Ty) (qualifiers : Qualifiers) (isAtomic : Bool) : Translate Ty := do
  let type ← if !isAtomic || type.isAtomic then pure type
    else
      if !(← profile).translation.hasAtomics then refuse "6.7.4.1" 3
      if type.isArray || type.isFunction then refuse "6.7.4.1" 4
      pure ((Ty.atomic type.unqualified).qualify type.qualifiers)
  if qualifiers = {} then return type
  if type.isFunction then undefined "6.7.4.1" 10
  if qualifiers.isRestrict && !isForRestrict deepest type then refuse "6.7.4.1" 2
  return type.qualify qualifiers
where
  /-- A pointer to an object, or an array of such pointers (C23 6.7.4.1p2). -/
  isForRestrict (fuel : Nat) (type : Ty) : Bool :=
    match fuel, type.unqualified with
    | _, .pointer to => to.isObject
    | _, .atomic (.pointer to) => to.isObject
    | fuel + 1, .array element _ => isForRestrict fuel element
    | _, _ => false

/-- The basic type that some words name, in any order (C23 6.7.3.1p2/3 to 6.7.3.1p2/26); `bits` is the width of a bit-precise one. Any other set of words breaks the constraint (C23 H.7p3/9 to H.7p3/12, 6.7.3.1p3, H.7p2). -/
def basicType (profile : Profile) (words : List String) (bits : Option Nat) : Except Stop Ty := do
  let count (word : String) : Nat := words.filter (· = word) |>.length
  let has (word : String) : Bool := count word ≠ 0
  -- Each word once, and only `long` twice.
  if words.any fun word => (if word = "long" then 2 else 1) < count word then refuse "6.7.3.1" 2
  if has "signed" && has "unsigned" then refuse "6.7.3.1" 2
  let isSigned := !has "unsigned"
  let hasSign := has "signed" || has "unsigned"
  let rest := words.filter fun word => word ≠ "signed" && word ≠ "unsigned"
  let isComplex := has "_Complex"
  let isImaginary := has "_Imaginary"
  if isComplex && isImaginary then refuse "6.7.3.1" 2
  if isComplex && !profile.floating.hasComplex then refuse "6.7.3.1" 3
  if isImaginary && !profile.floating.hasImaginary then refuse "G.2" 1
  let floating (own : FloatingType) : Except Stop Ty := do
    if hasSign then refuse "6.7.3.1" 2
    if own.isDecimal && !profile.floating.hasDecimal then refuse "6.7.3.1" 3
    if own.isDecimal && (isComplex || isImaginary) then refuse "6.7.3.1" 2
    return if isComplex then .complex own else if isImaginary then .imaginary own else .floating own
  let integer (of : Standard) : Except Stop Ty := do
    if isComplex || isImaginary then refuse "6.7.3.1" 2
    return .integer (.standard isSigned of)
  let extended? := (IntegerType.extendedOnes profile.integers.extended.length).find? fun (isSigned, number) => words = [IntegerType.extendedName isSigned number]
  if let some (isSigned, number) := extended? then return .integer (.extended isSigned number)
  match rest.filter (fun word => word ≠ "_Complex" && word ≠ "_Imaginary") with
  | ["void"] => if hasSign || isComplex || isImaginary then refuse "6.7.3.1" 2 else return .void
  | ["bool"] => if hasSign || isComplex || isImaginary then refuse "6.7.3.1" 2 else return .bool
  | ["char"] =>
    if isComplex || isImaginary then refuse "6.7.3.1" 2
    return if hasSign then .integer (.standard isSigned .signedChar) else .char
  | ["float"] => floating .float
  | ["double"] => floating .double
  | ["_Decimal32"] => floating .decimal32
  | ["_Decimal64"] => floating .decimal64
  | ["_Decimal128"] => floating .decimal128
  | ["_BitInt"] =>
    if isComplex || isImaginary then refuse "6.7.3.1" 2
    return .integer (.bitPrecise isSigned (bits.getD 1))
  | [] => if hasSign then integer .int else refuse "6.7.3.1" 2
  | ["int"] => integer .int
  | others =>
    let longs := count "long"
    let others := others.filter fun word => word ≠ "long" && word ≠ "int"
    if others = ["short"] && longs = 0 then integer .short
    else if others = ["double"] && longs = 1 && !has "int" then floating .longDouble
    else if others = [] && longs = 1 then integer .long
    else if others = [] && longs = 2 then integer .longLong
    else match others, longs, has "int" with
      | [word], 0, false => match (furtherName? word).bind (·.type? profile) with
        | some own => floating own
        | none => if (furtherName? word).isSome then undefined "H.7" 2 else refuse "6.7.3.1" 2
      | _, _, _ => refuse "6.7.3.1" 2

/-- A new tag in this scope, or the one that is there already in the same one (C23 6.7.3.4p4, 6.7.3.4p9/1, 6.7.3.4p9/2). Two kinds can't share a tag (C23 6.7.3.4p1/1). -/
def recordHere (isUnion : Bool) (name : Option String) : Translate Nat := do
  let unit := (← read).unit
  match name with
  | none => newRecord { isUnion, tag := none, unit }
  | some name =>
    match ← lookupTagHere name with
    | some (.record number) => if (← tags).isUnion number ≠ isUnion then refuse "6.7.3.4" 1 else return number
    | some (.enumeration _) => refuse "6.7.3.4" 1
    | none =>
      let number ← newRecord { isUnion, tag := some name, unit }
      bindTag name (.record number)
      return number

/-- Whether two types are the same, and not only compatible. Structures and enumerations that two definitions of one type declare in themselves are the same when they are compatible (C23 6.7.3.4p1/2). -/
def isSame (tags : Tags) (fuel : Nat) (a b : Ty) : Bool :=
  match fuel, a, b with
  | 0, _, _ => false
  | _, .record _, .record _ | _, .enumeration _, .enumeration _ => tags.compatible a b
  | fuel + 1, .pointer x, .pointer y | fuel + 1, .atomic x, .atomic y => isSame tags fuel x y
  | fuel + 1, .qualified p x, .qualified q y => p = q && isSame tags fuel x y
  | fuel + 1, .array x n, .array y m => n = m && isSame tags fuel x y
  | _, a, b => a = b || (a.isFunction && tags.compatible a b)

/-- The width of a bit-field (C23 6.7.3.2p4/1, 6.7.3.2p4/2, 6.7.3.2p5/1). -/
def bitWidth (parts : Parts) (type : Ty) (size : Tree Rule) (hasName : Bool) : Translate Nat := do
  let (profile, tags) := (← profile, ← tags)
  -- C23 6.7.3.2p5
  let some own := tags.integer type | refuse "6.7.3.2" 5
  let isNamed := own = .bool || own = .int || own = .unsignedInt || (match own with | .bitPrecise .. => true | _ => false)
  if (!isNamed && !profile.storage.ofBitField own) || (type.isAtomic && !profile.storage.hasAtomicBitFields) then refuse "6.7.3.2" 5
  let n ← integerValue (← parts.expression size) "6.7.3.2" 4
  if n < 0 || profile.integers.width own < n || (n = 0 && hasName) then refuse "6.7.3.2" 4
  return n.toNat

/-- The members that one declaration in a structure or a union declares (C23 6.7.3.2p10, 6.7.3.2p14/1). -/
def membersOf (parts : Parts) (tree : Tree Rule) : Translate (List Member) := do
  match tree with
  | .node .memberDeclaration 0 [attributes, list, declarators, _] =>
    visit tree
    let attributes ← attributesOf attributes
    let own ← parts.specifiers list false
    let some type := own.type | refuse "6.7.3.1" 2
    match declarators with
    | .missing =>
      -- C23 6.7.3.2p2, 6.7.3.2p15. An attribute has nothing here to which it could appertain (C23 6.7.3.2p9/2).
      if !own.isUntagged then refuse "6.7.3.2" 2
      if !attributes.isEmpty then undefined "6.7.3.2" 9
      return [{ name := none, type, alignment := own.alignment }]
    | declarators =>
      checkAttributes .member attributes
      let mut all : List Member := []
      for declarator in flattened declarators do
        match declarator with
        | .node .memberDeclarator 0 [declarator] =>
          let made ← parts.declarator .member type declarator
          checkAttributes .member made.attributes
          checkAlignment own.alignment made.type
          all := all ++ [{ name := made.name, type := made.type, alignment := own.alignment }]
        | .node .memberDeclarator _ [declarator, _, size] =>
          -- C23 6.7.6p2/2
          if own.alignment.isSome then refuse "6.7.6" 2
          let made ← match declarator with
            | .missing => pure { name := none, type }
            | declarator => parts.declarator .member type declarator
          let bits ← bitWidth parts made.type size made.name.isSome
          let type := if own.isPlainInt && !(← profile).storage.isBitFieldSigned then Ty.unsignedInt.qualify made.type.qualifiers else made.type
          all := all ++ [{ name := made.name, type, bits := some bits }]
        | _ => unsupported "6.7.3.2" 1
      return all
  | .node .memberDeclaration _ [own] =>
    let _ ← parts.declaration own
    return []
  | _ => unsupported "6.7.3.2" 1
where
  flattened : Tree Rule → List (Tree Rule)
    | .node .memberDeclaratorList 0 [one] => [one]
    | .node .memberDeclaratorList _ [list, _, one] => flattened list ++ [one]
    | _ => []
  /-- No specifier can ask for less than the type does (C23 6.7.6p5). -/
  checkAlignment (wanted : Option Nat) (type : Ty) : Translate Unit := do
    if let (some wanted, true) := (wanted, ← isComplete type) then
      if wanted ≠ 0 && wanted < (← extent type).alignment then refuse "6.7.6" 5

/-- The constraints for all members of a structure or a union (C23 6.7.3.2p3, 6.7.3.2p10/1, 6.7.3.2p10/2, 6.7.1p4, 6.7.3.2p11/1 to 6.7.3.2p11/3, 6.7.3.2p20/1). -/
def checkMembers (isUnion : Bool) (members : List Member) : Translate Unit := do
  let tags ← tags
  for member in members do if let some name := member.name then checkName name false
  let names := members.flatMap (namesOf tags deepest)
  if names.eraseDups.length ≠ names.length then refuse "6.7.1" 4
  for (member, at_) in members.zipIdx do
    let type := member.type
    let isLast := at_ + 1 = members.length
    if type.isFunction || type.isVariablyModified then refuse "6.7.3.2" 3
    if !(← isComplete type) then
      let isFlexible := isLast && !isUnion && 1 < names.length && (match type.unqualified with | .array _ .unknown => true | _ => false)
      if !isFlexible then refuse "6.7.3.2" 3
    if !isUnion && hasFlexible tags deepest type then refuse "6.7.3.2" 3
  if names.isEmpty then undefined "6.7.3.2" 10
where
  /-- The names that a member brings, those of an anonymous one as well (C23 6.7.3.2p15/2). -/
  namesOf (tags : Tags) (fuel : Nat) (member : Member) : List String :=
    match fuel, member.name, member.type.unqualified with
    | _, some name, _ => [name]
    | fuel + 1, none, .record number => if member.bits.isSome then [] else ((tags.members number).getD []).flatMap (namesOf tags fuel)
    | _, none, _ => []
  /-- Whether a structure ends in an array without a length, or a union has such a one in it. -/
  hasFlexible (tags : Tags) (fuel : Nat) (type : Ty) : Bool :=
    match fuel, type.unqualified with
    | fuel + 1, .record number =>
      let members := (tags.members number).getD []
      if tags.isUnion number then members.any fun member => hasFlexible tags fuel member.type
      else (members.getLast?.map fun member => match member.type.unqualified with | .array _ .unknown => true | _ => false).getD false
    | _, _ => false

/-- C23 6.7.3.2, 6.7.3.4. `isAlone` is whether nothing but a semicolon follows, which declares the tag in this scope (C23 6.7.3.2p6/1 to 6.7.3.2p6/3, 6.7.3.2p8/1, 6.7.3.2p8/2, 6.7.3.2p9/1, 6.7.3.4p3/1 to 6.7.3.4p3/3, 6.7.3.4p10/1 to
6.7.3.4p10/9, 6.7.3.4p11/1 to 6.7.3.4p11/6, 6.7.3.4p12/1 to 6.7.3.4p12/3, 6.7.3.4p13/1 to 6.7.3.4p13/5). -/
def recordSpecifier (parts : Parts) (tree : Tree Rule) (isAlone : Bool) : Translate Specifiers := do
  let nameOf (tree : Tree Rule) : Translate (Option String) := do
    match tree with
    | .missing => return none
    | tree => return some (← textOf tree)
  match tree with
  | .node .structOrUnionSpecifier 0 [kind, attributes, name, _, list, _] =>
    let isUnion := (← textOf kind) = "union"
    checkAttributes (.record true) (← attributesOf attributes)
    let name ← nameOf name
    let number ← recordHere isUnion name
    let before := (← tags).members number
    -- One definition of a type can't be in another one (C23 6.7.3.4p1/2).
    if (← get).tags.records[number]?.map (·.isOpen) = some true then refuse "6.7.3.4" 1
    let setOpen (isOpen : Bool) : Translate Unit :=
      modify fun state => { state with tags := { state.tags with records := state.tags.records.modify number ({ · with isOpen }) } }
    setOpen true
    let mut members : List Member := []
    for declaration in declarations list do
      members := members ++ (← membersOf parts declaration)
    setOpen false
    checkMembers isUnion members
    match before with
    | some before =>
      let tags ← tags
      let isSameMember (a b : Member) : Bool := a.name = b.name && a.bits = b.bits && a.alignment = b.alignment && isSame tags deepest a.type b.type
      if before.length ≠ members.length || !(before.zip members).all fun (a, b) => isSameMember a b then refuse "6.7.3.4" 1
    | none =>
      -- C23 6.7.3.4p5, 6.2.5p27/4
      modify fun state => { state with tags := { state.tags with records := state.tags.records.modify number ({ · with members := some members }) } }
    return { type := some (.record number), declares := name.isSome, isUntagged := name.isNone }
  | .node .structOrUnionSpecifier _ [kind, attributes, name] =>
    let isUnion := (← textOf kind) = "union"
    let attributes ← attributesOf attributes
    -- C23 6.7.3.2p6, 6.7.3.4p3
    if !attributes.isEmpty && !isAlone then refuse "6.7.3.4" 3
    checkAttributes (.record false) attributes
    let name ← textOf name
    if isAlone then return { type := some (.record (← recordHere isUnion (some name))), declares := true }
    match ← lookupTag name with
    | some (.record number) =>
      if (← tags).isUnion number ≠ isUnion then refuse "6.7.3.4" 1
      return { type := some (.record number), declares := true }
    | some (.enumeration _) => refuse "6.7.3.4" 1
    | none => return { type := some (.record (← recordHere isUnion (some name))), declares := true }
  | _ => unsupported "6.7.3.2" 1
where
  declarations : Tree Rule → List (Tree Rule)
    | .node .memberDeclarationList 0 [one] => [one]
    | .node .memberDeclarationList _ [list, one] => declarations list ++ [one]
    | _ => []

/-- The type of an enumeration constant that is one more than the one before, where that type doesn't have the value (C23 6.7.3.3p12/8 to 6.7.3.3p12/13). -/
def nextType (profile : Profile) (type : IntegerType) (n : Int) : Option IntegerType :=
  let isSigned := profile.integers.isSigned type
  let standard := [Standard.signedChar, .short, .int, .long, .longLong].map (IntegerType.standard isSigned)
  let extended := (List.range profile.integers.extended.length).map (IntegerType.extended isSigned)
  (standard ++ extended).find? (profile.integers.represents · n)

/-- C23 6.7.3.3, 6.4.5.4p2/1, 6.4.5.4p2/2, 6.7.1p6/5, 6.7.3.3p3/1, 6.7.3.3p4/1, 6.7.3.3p5/1 to 6.7.3.3p5/3, 6.7.3.3p6/1 to 6.7.3.3p6/5, 6.7.3.3p8/1, 6.7.3.3p8/2, 6.7.3.3p9/1, 6.7.3.3p9/2, 6.7.3.3p10/1 to 6.7.3.3p10/6, 6.7.3.3p12/1 to
6.7.3.3p12/7, 6.7.3.3p15/1 to 6.7.3.3p15/3, 6.7.3.3p16/1, 6.7.3.4p2/1 to 6.7.3.4p2/3, 6.7.3.4p6 -/
def enumSpecifier (parts : Parts) (tree : Tree Rule) (isAlone : Bool) : Translate Specifiers := do
  let profile ← profile
  let unit := (← read).unit
  let fixed (tree : Tree Rule) : Translate (Option IntegerType) := do
    match tree with
    | .node .enumTypeSpecifier _ [_, list] =>
      -- C23 6.7.3.3p5
      let own ← parts.specifiers list false
      let some type := own.type | refuse "6.7.3.3" 5
      match type.nonAtomic with
      | .integer (.bitPrecise ..) => refuse "6.7.3.3" 5
      | .integer own => return some own
      | _ => refuse "6.7.3.3" 5
    | _ => return none
  let here (name : Option String) (underlying : Option IntegerType) : Translate Nat := do
    let made : EnumerationType := { tag := name, underlying, isFixed := underlying.isSome, unit }
    match name with
    | none => newEnumeration made
    | some name =>
      match ← lookupTagHere name with
      | some (.enumeration number) =>
        -- C23 6.7.3.3p7, 6.7.3.3p8
        let before := ((← tags).enumerations[number]?).getD made
        if before.isFixed ≠ underlying.isSome then refuse "6.7.3.3" 8
        if before.isFixed && before.underlying ≠ underlying then refuse "6.7.3.3" 7
        return number
      | some (.record _) => refuse "6.7.3.4" 1
      | none =>
        let number ← newEnumeration made
        bindTag name (.enumeration number)
        return number
  match tree with
  | .node .enumSpecifier 2 [_, name, underlying] =>
    let name ← textOf name
    let underlying ← fixed underlying
    if underlying.isSome then
      -- C23 6.7.3.3p6
      if !isAlone then refuse "6.7.3.3" 6
      return { type := some (.enumeration (← here (some name) underlying)), declares := true }
    match ← lookupTag name with
    | some (.enumeration number) =>
      -- C23 6.7.3.4p2
      if !(← isComplete (.enumeration number)) then refuse "6.7.3.4" 2
      return { type := some (.enumeration number), declares := true }
    | some (.record _) => refuse "6.7.3.4" 1
    | none => refuse "6.7.3.4" 2
  | .node .enumSpecifier _ (_ :: attributes :: name :: underlying :: _ :: list :: _) =>
    checkAttributes (.enumeration true) (← attributesOf attributes)
    let name ← match name with
      | .missing => pure none
      | name => some <$> textOf name
    let underlying ← fixed underlying
    let number ← here name underlying
    let before := (((← tags).enumerations[number]?).bind (·.constants))
    let type : Ty := .enumeration number
    let mut constants : List (String × Int) := []
    let mut last : Option (Int × IntegerType) := none
    for own in enumerators list do
      let .node .enumerator way (constant :: attributes :: rest) := own | unsupported "6.7.3.3" 1
      visit own
      checkAttributes .enumerator (← attributesOf attributes)
      let name ← textOf constant
      let (n, own) ← match way, rest with
        | 1, [_, value] =>
          let value ← valueOf (← parts.expression value)
          let n ← integerValue value "6.7.3.3" (if underlying.isSome then 3 else 4)
          let tags ← tags
          pure (n, if profile.integers.represents .int n then IntegerType.int else (tags.integer value.type).getD .int)
        | _, _ =>
          match last with
          | none => pure (0, IntegerType.int)
          | some (before, own) =>
            -- C23 6.7.3.3p3/2
            if underlying.isSome && !profile.integers.represents (underlying.getD .int) (before + 1) then refuse "6.7.3.3" 3
            if profile.integers.represents own (before + 1) then pure (before + 1, own)
            else match nextType profile own (before + 1) with
              | some own => pure (before + 1, own)
              | none => if underlying.isSome then pure (before + 1, own) else refuse "6.7.3.3" 4
      if let some underlying := underlying then
        if !profile.integers.represents underlying n then refuse "6.7.3.3" 3
      last := some (n, own)
      constants := constants ++ [(name, n)]
      let constantType : Ty := if underlying.isSome then type else .integer own
      -- C23 6.7.3.3p14
      if let some known := ← lookupHere name then
        match known.entity, before with
        | .enumerator m, some _ => if m ≠ n then refuse "6.7.3.4" 1
        | _, _ => refuse "6.7.1" 4
      bind name { entity := .enumerator n, type := constantType }
    let values := constants.map (·.2)
    let isSmall := values.all (profile.integers.represents .int)
    -- C23 6.7.3.3p4/2, 6.7.3.3p13
    let compatibleType := underlying.getD (profile.integers.ofEnumeration values)
    if !values.all (profile.integers.represents compatibleType) then refuse "6.7.3.3" 4
    if let some before := before then
      if before.length ≠ constants.length || !constants.all before.contains then refuse "6.7.3.4" 1
    modify fun state => { state with tags := { state.tags with enumerations := state.tags.enumerations.modify number ({ · with underlying := some compatibleType, constants := some constants }) } }
    -- C23 6.7.3.3p15, 6.7.3.3p16
    for (name, n) in constants do
      bind name { entity := .enumerator n, type := if underlying.isNone && isSmall then .int else type }
    return { type := some type, declares := true }
  | _ => unsupported "6.7.3.3" 1
where
  enumerators : Tree Rule → List (Tree Rule)
    | .node .enumeratorList 0 [one] => [one]
    | .node .enumeratorList _ [list, _, one] => enumerators list ++ [one]
    | _ => []

/-- C23 6.7.3.6. An operand is only evaluated where its type is variably modified (C23 6.7.3.6p4/4, 6.7.3.6p4/1 to 6.7.3.6p4/3, 6.7.3.6p5/2). -/
def typeofSpecifier (parts : Parts) (isUnqualified : Bool) (argument : Tree Rule) : Translate Ty := do
  let type ← match argument with
    | .node .typeofSpecifierArgument 0 [own] =>
      let before := (← get).sizes
      let typed ← unevaluated (parts.expression own)
      -- C23 6.7.3.6p3
      if typed.bits.isSome then refuse "6.7.3.6" 3
      -- The lengths in its type have been evaluated where that was declared, unless it is declared in the operand itself.
      if !typed.type.isVariablyModified then modify fun state => { state with sizes := before }
      pure typed.type
    | .node .typeofSpecifierArgument _ [name] => plainTypeName parts name
    | _ => unsupported "6.7.3.6" 1
  -- C23 6.7.3.6p5/1
  return if isUnqualified then type.nonAtomic else type

/-- The alignment that a specifier asks for (C23 6.7.6p3/1, 6.7.6p3/2, 6.7.6p6, 6.2.8p4/3). -/
def alignmentOf (parts : Parts) (tree : Tree Rule) : Translate Nat := do
  let storage := (← profile).storage
  match tree with
  | .node .alignmentSpecifier 0 [_, _, name, _] =>
    let type ← unevaluated (plainTypeName parts name)
    if type.isFunction || !(← isComplete type) then refuse "6.5.4.5" 1
    return (← extent type).alignment
  | .node .alignmentSpecifier _ [_, _, own, _] =>
    let n ← integerValue (← parts.expression own) "6.7.6" 3
    -- A power of two that an object can have (C23 6.2.8p4).
    if n < 0 || (n ≠ 0 && 2 ^ Nat.log2 n.toNat ≠ n.toNat) || storage.greatestExtended < n then refuse "6.7.6" 3
    return n.toNat
  | _ => unsupported "6.7.6" 1

/-- What a list of specifiers says, in any order (C23 6.7.3.1p2/2, 6.7.1p9/1, 6.7.1p9/2, 6.7.3.1p2/1, 6.7.3.1p2/27 to 6.7.3.1p2/31, 6.7.3.1p4/1 to 6.7.3.1p4/4, 6.7.3.2p9/3, 6.7.3.2p9/4, 6.7.5p5, 6.7.6p7/1 to 6.7.6p7/3, 6.7.3.5p2). -/
def specifiersOf (parts : Parts) (tree : Tree Rule) (isAlone : Bool) : Translate Specifiers := do
  let mut result : Specifiers := {}
  let mut words : List String := []
  let mut bits : Option Nat := none
  let mut other : Option Ty := none
  let mut attributes : List Attribute := []
  for own in flattened tree do
    visit own
    match own with
    | .node .storageClassSpecifier _ [word] => result := { result with storage := result.storage ++ [← textOf word] }
    | .node .functionSpecifier way _ => result := if way = 0 then { result with isInline := true } else { result with isNoReturn := true }
    | .node .typeQualifier way _ =>
      let more : Qualifiers := match way with
        | 0 => { isConst := true }
        | 1 => { isRestrict := true }
        | 2 => { isVolatile := true }
        | _ => {}
      result := { result with qualifiers := result.qualifiers.union more, isAtomic := result.isAtomic || way = 3 }
    | .node .alignmentSpecifier way children =>
      let n ← alignmentOf parts (.node .alignmentSpecifier way children)
      result := { result with alignment := some (max n (result.alignment.getD 0)) }
    | .node .typeSpecifier way children =>
      let one (type : Ty) : Translate (Option Ty) := do
        if other.isSome then refuse "6.7.3.1" 2
        return some type
      match way, children with
      | 9, [_, _, width, _] =>
        words := words ++ ["_BitInt"]
        bits := some (← integerValue (← parts.expression width) "6.7.3.1" 4).toNat
      | 15, [.node .atomicTypeSpecifier _ [_, _, name, _]] =>
        if !(← profile).translation.hasAtomics then refuse "6.7.3.5" 2
        let type ← plainTypeName parts name
        -- C23 6.7.3.5p3
        if type.isArray || type.isFunction || type.isAtomic || type.qualifiers ≠ {} then refuse "6.7.3.5" 3
        other ← one (.atomic type)
      | 16, [inner] =>
        let made ← recordSpecifier parts inner isAlone
        other ← one (made.type.getD .void)
        result := { result with declares := result.declares || made.declares, isUntagged := made.isUntagged }
      | 17, [inner] =>
        let made ← enumSpecifier parts inner isAlone
        other ← one (made.type.getD .void)
        result := { result with declares := true }
      | 18, [inner] =>
        match ← lookup (← textOf inner) with
        | some own => other ← one own.type
        | none => refuse "6.7.9" 1
      | 19, [.node .typeofSpecifier way [_, _, argument, _]] => other ← one (← typeofSpecifier parts (way = 1) argument)
      | _, [word] => words := words ++ [← textOf word]
      | _, _ => unsupported "6.7.3.1" 1
    | .node .attributeSpecifierSequence .. => attributes := attributes ++ (← attributesOf own)
    | _ => unsupported "6.7.3.1" 1
  let type ← match other, words with
    | some type, [] => pure (some type)
    | some _, _ => refuse "6.7.3.1" 2
    | none, [] => pure none
    | none, all =>
      if let some width := bits then
        -- C23 6.7.3.1p4
        if width < (if all.contains "unsigned" then 1 else 2) || (← profile).integers.mostBits < width then refuse "6.7.3.1" 4
      some <$> exactly (basicType (← profile) all bits)
  -- What stands behind the specifiers appertains to the type (C23 6.7.1p9).
  checkAttributes (if (type.map (·.isFunction)).getD false then .functionType else .other) attributes
  let type ← type.mapM (withProperty · attributes)
  let isPlainInt := words.contains "int" && !words.contains "signed" && !words.contains "unsigned" && type = some .int
  match type with
  | some type => return { result with type := some (← qualifiedType type result.qualifiers result.isAtomic), isPlainInt }
  | none => return result
where
  flattened : Tree Rule → List (Tree Rule)
    | .node .declarationSpecifiers 0 [one, attributes] | .node .specifierQualifierList 0 [one, attributes] =>
      flattened one ++ (match attributes with | .missing => [] | attributes => [attributes])
    | .node .declarationSpecifiers _ [one, rest] | .node .specifierQualifierList _ [one, rest] => flattened one ++ flattened rest
    | .node .declarationSpecifier _ [one] | .node .typeSpecifierQualifier _ [one] => flattened one
    | .missing => []
    | other => [other]

/-! ## Declarators -/

/-- The qualifiers of a list, and whether `_Atomic` is among them (C23 6.7.4.1p1). -/
def qualifiersOf : Tree Rule → Qualifiers × Bool
  | .node .typeQualifierList 0 [one] => qualifiersOf one
  | .node .typeQualifierList _ [list, one] =>
    let ((a, x), (b, y)) := (qualifiersOf list, qualifiersOf one)
    (a.union b, x || y)
  | .node .typeQualifier way _ => match way with
    | 0 => ({ isConst := true }, false)
    | 1 => ({ isRestrict := true }, false)
    | 2 => ({ isVolatile := true }, false)
    | _ => ({}, true)
  | _ => ({}, false)

/-- The pointers in front of a declarator, the first one right behind the type (C23 6.7.7.2p1/1 to 6.7.7.2p1/5). -/
def pointersTo (type : Ty) : Tree Rule → Translate Ty
  | .node .pointer _ (_ :: attributes :: qualifiers :: rest) => do
    checkAttributes .other (← attributesOf attributes)
    let (own, isAtomic) := qualifiersOf qualifiers
    let type ← qualifiedType (.pointer type) own isAtomic
    match rest with
    | [next] => pointersTo type next
    | _ => return type
  | _ => return type

/-- Whether a declarator is an identifier, or nothing at all, but for parentheses: what stands around it is the outermost derivation (C23 6.7.7.1p1). -/
def isInnermost : Tree Rule → Bool
  | .missing => true
  | .node .declarator _ [.missing, direct] => isInnermost direct
  | .node .directDeclarator 0 _ => true
  | .node .directDeclarator 1 [_, inner, _] => isInnermost inner
  | _ => false

/-- The length of an array in a declarator, and `static` with its expression (C23 6.7.7.3, 6.7.7.3p1/1, 6.7.7.3p4/1, 6.7.7.3p4/3, 6.7.7.3p4/4, 6.10.10.4p1/16, 6.10.10.4p1/17). -/
def lengthOf (parts : Parts) (setting : Setting) (element : Ty) (size : Option (Tree Rule)) (isUnsaid : Bool) : Translate (Length × Option Expr) := do
  let isParameter := match setting with
    | .parameter _ => true
    | _ => false
  if isUnsaid then
    -- C23 6.7.7.3p4/2, 6.9.2p6
    if !isParameter && (← scopeKind) ≠ .prototype then undefined "6.7.7.3" 4
    if setting = .parameter true then refuse "6.9.2" 6
    return (.unsaid, none)
  match size with
  | none => return (.unknown, none)
  | some size =>
    let own ← valueOf (← parts.expression size)
    -- C23 6.7.7.3p1/2, 6.7.7.3p1/3
    if !own.type.isInteger then refuse "6.7.7.3" 1
    if (own.known.isInteger || own.known.isExtended) && !element.isVariableLength then
      match own.known.value with
      | some (.integer n) => if n ≤ 0 then refuse "6.7.7.3" 1 else return (.known n.toNat, some own.expr)
      | _ => refuse "6.6" 4
    if !(← profile).translation.hasVariableLength && !isParameter then refuse "6.7.7.3" 4
    -- In a prototype the length is as good as not said (C23 6.7.7.3p5/1).
    if (← scopeKind) = .prototype || (← get).body.isNone then
      if (← isFileScope) then refuse "6.7.7.3" 2
      return (.unsaid, some own.expr)
    return (← newLength own.expr, some own.expr)

/-- One parameter (C23 6.7.7.4p5, 6.7.7.4p12/1, 6.7.7.4p12/2, 6.9.2p8/2). -/
def parameterOf (parts : Parts) (isDefinition : Bool) (tree : Tree Rule) : Translate Parameter := do
  match tree with
  | .node .parameterDeclaration way [attributes, list, declarator] =>
    visit tree
    let attributes ← attributesOf attributes
    let own ← parts.specifiers list false
    -- C23 6.7.7.4p2, 6.7.6p2, 6.7.5p2
    if own.storage.any (· ≠ "register") || 1 < own.storage.length then refuse "6.7.7.4" 2
    if own.alignment.isSome then refuse "6.7.6" 2
    if own.isInline || own.isNoReturn then refuse "6.7.5" 2
    let some type := own.type | refuse "6.7.3.1" 2
    let made ← match way, declarator with
      | _, .missing => pure { name := none, type }
      | _, declarator => parts.declarator (.parameter isDefinition) type declarator
    checkAttributes .object (attributes ++ made.attributes)
    let type ← match made.type with
      -- C23 6.7.7.4p6/1, 6.7.7.4p7
      | .array element _ => pure ((Ty.pointer element).qualify made.inBrackets)
      | .function .. => pure (.pointer made.type)
      | type => pure type
    let atLeast := match made.type, made.atLeast with
      | .array element _, some count => some (count, element)
      | _, _ => none
    return { name := made.name, type, isRegister := own.storage.contains "register", atLeast }
  | _ => unsupported "6.7.7.4" 5

/-- The parameters of a function, and whether it takes more of them than it says (C23 6.7.7.4p5, 6.7.7.4p8, 6.7.7.4p9, 6.7.7.4p13/1, 6.7.7.4p13/2). Each name is declared for what follows it (C23 6.7.1p8/2, 6.7.7.4p11). -/
def parametersOf' (parts : Parts) (isDefinition : Bool) (tree : Tree Rule) : Translate (List Parameter × Bool) := do
  let (list, isVariadic) := match tree with
    | .node .parameterTypeList 0 [list] => (flattened list, false)
    | .node .parameterTypeList 1 [list, _, _] => (flattened list, true)
    | .node .parameterTypeList _ _ => ([], true)
    | _ => ([], false)
  let mut all : List Parameter := []
  for own in list do
    let made ← parameterOf parts isDefinition own
    if let some name := made.name then
      if (← lookupHere name).isSome then refuse "6.7.1" 4
      if isDefinition then
        -- Its parameters are objects of the function (C23 6.9.2p10/2).
        let number ← newAutomatic { name, type := made.type }
        bind name { entity := .object (.automatic number) none, type := made.type, isRegister := made.isRegister }
      else bind name { entity := .object (.automatic 0) none, type := made.type, isRegister := made.isRegister }
    else if isDefinition && !made.type.isVoid then
      let _ ← newAutomatic { name := "", type := made.type }
    all := all ++ [made]
  match all, isVariadic with
  | [one], false =>
    if one.type.isVoid && one.name.isNone then
      -- C23 6.7.7.4p9: `void` alone, without qualifiers and without `register`.
      if one.type ≠ .void || one.isRegister then undefined "6.7.7.4" 9
      return ([], false)
  | _, _ => pure ()
  if all.any (·.type.isVoid) then
    -- C23 6.9.2p5, 6.7.7.4p3
    if isDefinition then (if all.length = 1 then refuse "6.9.2" 5 else refuse "6.7.7.4" 3)
  if isDefinition then
    for own in all do
      if !(← isComplete own.type) then refuse "6.7.7.4" 3
  return (all, isVariadic)
where
  flattened : Tree Rule → List (Tree Rule)
    | .node .parameterList 0 [one] => [one]
    | .node .parameterList _ [list, _, one] => flattened list ++ [one]
    | _ => []

/-- A declarator from the outside to the inside: each form makes another type of the one that stands in front (C23 6.7.7.1p4 to 6.7.7.4p4). Abstract ones are read in the same way, with nothing where the name would be (C23 6.7.8p2/3,
6.7.8p2/4, 6.2.5p25/3, 6.7.7.1p4/1 to 6.7.7.1p4/4, 6.7.7.1p5/1 to 6.7.7.1p5/3, 6.7.7.1p6/1 to 6.7.7.1p6/4, 6.7.7.3p3/1 to 6.7.7.3p3/5, 6.7.7.4p4/1, 6.7.7.4p4/2, 6.7.7.4p4/4, 6.7.7.1p7). -/
def declaratorOf (parts : Parts) (fuel : Nat) (setting : Setting) (type : Ty) (tree : Tree Rule) : Translate Declarator := do
  match fuel with
  | 0 => unsupported "6.7.7.1" 7
  | fuel + 1 =>
    let inner (type : Ty) (tree : Tree Rule) : Translate Declarator := declaratorOf parts fuel setting type tree
    match tree with
    | .missing => return { name := none, type }
    | .node .declarator _ [pointer, direct] =>
      let own ← inner (← pointersTo type pointer) direct
      return { own with isPlain := own.isPlain && (match pointer with | .missing => true | _ => false) }
    | .node .abstractDeclarator 0 [pointer] => return { name := none, type := ← pointersTo type pointer }
    | .node .abstractDeclarator _ [pointer, direct] => inner (← pointersTo type pointer) direct
    | .node .directDeclarator 0 [name, attributes] => return { name := some (← textOf name), type, attributes := ← attributesOf attributes }
    | .node .directDeclarator 1 [_, own, _] | .node .directAbstractDeclarator 0 [_, own, _] => inner type own
    | .node .directDeclarator 2 [own, attributes] | .node .directAbstractDeclarator 1 [own, attributes] =>
      checkAttributes .other (← attributesOf attributes)
      array fuel type own
    | .node .directDeclarator _ [own, attributes] | .node .directAbstractDeclarator _ [own, attributes] =>
      let attributes ← attributesOf attributes
      checkAttributes .functionType attributes
      function fuel type own attributes
    | _ => unsupported "6.7.7.1" 1
where
  array (fuel : Nat) (type : Ty) (tree : Tree Rule) : Translate Declarator := do
    let some (own, hasStatic, qualifiers, size, isUnsaid) := partsOfArray tree | unsupported "6.7.7.3" 1
    -- C23 6.7.7.3p1/4
    if type.isFunction || !(← isComplete type) then refuse "6.7.7.3" 1
    let isOutermost := isInnermost own && (match setting with | .parameter _ => true | _ => false)
    let (inBrackets, isAtomic) := qualifiersOf qualifiers
    -- C23 6.7.7.3p1/5
    if (hasStatic || inBrackets ≠ {} || isAtomic) && !isOutermost then refuse "6.7.7.3" 1
    let (length, count) ← lengthOf parts setting type size isUnsaid
    let made ← declaratorOf parts fuel setting (.array type length) own
    return { made with isPlain := false, atLeast := if hasStatic then count else made.atLeast, inBrackets := if isOutermost then inBrackets else made.inBrackets }
  partsOfArray : Tree Rule → Option (Tree Rule × Bool × Tree Rule × Option (Tree Rule) × Bool)
    | .node .arrayDeclarator 0 [own, _, qualifiers, size, _] | .node .arrayAbstractDeclarator 0 [own, _, qualifiers, size, _] =>
      some (own, false, qualifiers, (match size with | .missing => none | size => some size), false)
    | .node .arrayDeclarator 1 [own, _, _, qualifiers, size, _] | .node .arrayAbstractDeclarator 1 [own, _, _, qualifiers, size, _] => some (own, true, qualifiers, some size, false)
    | .node .arrayDeclarator 2 [own, _, qualifiers, _, size, _] | .node .arrayAbstractDeclarator 2 [own, _, qualifiers, _, size, _] => some (own, true, qualifiers, some size, false)
    | .node .arrayDeclarator _ [own, _, qualifiers, _, _] => some (own, false, qualifiers, none, true)
    | .node .arrayAbstractDeclarator _ [own, _, _, _] => some (own, false, .missing, none, true)
    | _ => none
  function (fuel : Nat) (type : Ty) (tree : Tree Rule) (attributes : List Attribute) : Translate Declarator := do
    match tree with
    | .node _ _ [own, _, list, _] =>
      -- C23 6.7.7.4p1
      if type.isFunction || type.isArray then refuse "6.7.7.4" 1
      let isDefinition := setting = .definition && isInnermost own
      let (parameters, isVariadic) ← if isDefinition then parametersOf' parts true list else inScope .prototype (parametersOf' parts false list)
      -- What it returns has no qualifiers and isn't atomic (C23 6.7.7.4p4/3).
      let types := Parameters.ofList (parameters.map (·.type.unqualified))
      let made ← declaratorOf parts fuel setting (← withProperty (.function type.nonAtomic types isVariadic) attributes) own
      return { made with isPlain := false, parameters := if isInnermost own then some parameters else made.parameters }
    | _ => unsupported "6.7.7.4" 4

/-- C23 6.7.8, 6.7.8p2/1, 6.7.8p2/2: the type, and the alignment that an alignment specifier in it asks for. -/
def typeNameOf (parts : Parts) (tree : Tree Rule) : Translate (Ty × Option Nat) := do
  match tree with
  | .node .typeName _ [list, declarator] =>
    visit tree
    let own ← parts.specifiers list false
    let some type := own.type | refuse "6.7.3.1" 2
    return ((← parts.declarator .typeName type declarator).type, own.alignment)
  | _ => unsupported "6.7.8" 1

end Translate

end IsoC
