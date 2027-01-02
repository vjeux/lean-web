import IsoC.Translate.Reading

/-!
# Initializers

C23 6.7.11: which part of an object each expression in an initializer is for, which value it gives to it, and how long an array without a length is.
-/

namespace IsoC

open Grammar (Rule)

namespace Translate

/-- An object in braces, or one in it that has no braces of its own, and the next part of it that waits for a value (C23 6.7.11p18/1, 6.7.11p21/3). -/
structure Current where
  type : Ty
  /-- Where it begins, in bits. -/
  offset : Nat
  next : Nat := 0

/-- One initializer of a list, and its designators (C23 6.7.11p1/3). -/
structure Item where
  designators : List (Tree Rule)
  own : Tree Rule
  /-- What its expression is, once it has been read. -/
  typed : Option Typed := none

/-- The string literal that an initializer is, by its token: nothing else can give its elements to an array (C23 6.7.11p15, 6.7.11p16). -/
def literalIn : Tree Rule → Option Nat
  | .node .primaryExpression 2 [.part at_ _] => some at_
  | .node .primaryExpression _ _ => none
  | .node _ _ [inner] => literalIn inner
  | _ => none

/-- The members of a structure or a union that take part in an initialization: those with a name, and the anonymous ones (C23 6.7.11p10/1), but for an array without a length at the end, which is no part of what is initialized. -/
def membersToFill (number : Nat) : Translate (List Placed) := do
  let (profile, tags) := (← profile, ← tags)
  let some layout := layout? profile tags number | refuse "6.7.11" 4
  return layout.members.filter fun own =>
    (own.member.name.isSome || own.member.bits.isNone) && (match own.member.type.unqualified with | .array _ .unknown => false | _ => true)

/-- The part with a number of an object: an element, a member, or of a union the first one (C23 6.7.11p18/2). None where there is none any more. -/
def partAt (own : Current) (number : Nat) : Translate (Option Part) := do
  match own.type.unqualified with
  | .array _ length =>
    let .array element _ := own.type | return none
    let isThere := match length with
      | .known count => number < count
      | _ => true
    if !isThere then return none
    let size := (← extent element).size
    return some { offset := own.offset + number * size * (← profile).integers.byteBits, type := element }
  | .record record =>
    let members ← membersToFill record
    if (← tags).isUnion record && number ≠ 0 then return none
    return members[number]?.map fun one => { offset := own.offset + one.offset, bits := one.member.bits, type := one.member.type.qualify own.type.qualifiers }
  | _ => return none

/-- Where a designator leads from an object: the objects that are passed, the innermost one first, and the part (C23 6.7.11p7/1 to 6.7.11p7/4, 6.7.11p8/1 to 6.7.11p8/3, 6.7.11p3). -/
def designated (parts : Parts) (own : Current) (designator : Tree Rule) : Translate (List Current × Part) := do
  match designator with
  | .node .designator 0 [_, index, _] =>
    let .array .. := own.type | refuse "6.7.11" 7
    let n ← integerValue (← parts.expression index) "6.7.11" 7
    if n < 0 then refuse "6.7.11" 7
    match ← partAt own n.toNat with
    | some part => return ([{ own with next := n.toNat + 1 }], part)
    | none => refuse "6.7.11" 3
  | .node .designator _ [_, name] =>
    let .record number := own.type.nonAtomic | refuse "6.7.11" 8
    let name ← textOf name
    match ← throughMembers deepest own number name with
    | some found => return found
    | none => refuse "6.7.11" 8
  | _ => unsupported "6.7.11" 1
where
  throughMembers (fuel : Nat) (own : Current) (number : Nat) (name : String) : Translate (Option (List Current × Part)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let isUnion := (← tags).isUnion number
      for (one, at_) in (← membersToFill number).zipIdx do
        let part : Part := { offset := own.offset + one.offset, bits := one.member.bits, type := one.member.type.qualify own.type.qualifiers }
        -- Behind a member of a union comes none.
        let here := { own with next := if isUnion then deepest * deepest else at_ + 1 }
        if one.member.name = some name then return some ([here], part)
        if one.member.name.isNone then
          if let .record inner := one.member.type.unqualified then
            if let some (passed, found) ← throughMembers fuel { type := part.type, offset := part.offset } inner name then return some (passed ++ [here], found)
      return none

/-- The elements of a string literal for an array, when it can have them (C23 6.7.11p15/1, 6.7.11p15/2, 6.7.11p16/1, 6.7.11p16/2, 6.7.11p3): its type with a length, and the bytes, so many as there is room for. -/
def fromLiteral (type : Ty) (token : Nat) : Translate (Option (Ty × Typed)) := do
  let .array element length := type | return none
  let .integer own := element.unqualified | return none
  let profile ← profile
  let text ← tokenAt token
  let (units, unit, encoding) ← exactly (stringLiteral profile (text.text :: text.more))
  let isNarrow := encoding = .ordinary || encoding = .utf8
  if !(if isNarrow then own.isCharacter else own = unit) then undefined "6.7.11" 17
  let count ← match length with
    | .known count => if count < units.length - 1 then refuse "6.7.11" 3 else pure count
    | .unknown => pure units.length
    | _ => refuse "6.7.11" 4
  let units := units.take count ++ List.replicate (count - units.length) 0
  let type : Ty := .array element (.known count)
  -- Whether each of them is a value of the element's type, too (C23 6.7.2p5/4).
  let isExact ← units.allM fun (n : Nat) => return profile.integers.represents own (← exactly (convertInteger profile.integers unit n))
  let value : Typed := .constant (.bytes (bytesOfUnits profile own units)) type { isRecord := true }
  return some (type, { value with given := some (type, { stop := if isExact then none else some (.refused ⟨"6.7.2", 5⟩) }) })

/-- A part that an initializer has had a value for, and that gets another one: nobody has to evaluate the first one (C23 6.7.11p20). -/
def overridden (profile : Profile) (tags : Tags) (before : List (Part × Typed)) (own : Part) : List (Part × Typed) :=
  let bits (part : Part) : Nat := match part.bits with
    | some width => width
    | none => ((extent? profile tags part.type).map (·.size)).getD 0 * profile.integers.byteBits
  before.map fun (part, value) =>
    if own.offset ≤ part.offset && part.offset + bits part ≤ own.offset + bits own && own.type = part.type then
      match value.expr with
      | .done .. => (part, value)
      | expr => (part, { value with expr := .branch (.node (.choose "6.7.11" 20) []) expr (.done (.value .nothing)) })
    else (part, value)

/-- The value that an initializer gives to a scalar, converted as if by assignment (C23 6.7.11p12/2). What has to be constant is the expression in front of that (C23 6.6p9). -/
def initialValue (type : Ty) (typed : Typed) : Translate Typed := do
  let value ← assigned type typed "6.7.11" 12
  let value := { value with given := some (typed.type, typed.known) }
  return if typed.known.isConstant && !value.known.isConstant then { value with known := { value.known with isExtended := true } } else value

/-- All initializers of a list in braces, for the object that the braces are for. What has no value of its own stays out, and becomes zero (C23 6.7.11p20, 6.7.11p22). The last result is the greatest number of an element behind those that
have a value, for an array without a length (C23 6.7.11p23, 6.7.11p18/3, 6.7.11p18/4, 6.7.11p19/1 to 6.7.11p19/3, 6.7.11p21/1, 6.7.11p3). -/
def fill (parts : Parts) (whole : Current) (fuel : Nat) (items : List Item) (path : List Current) (found : List (Part × Typed)) (most : Nat) : Translate (List (Part × Typed) × Nat) := do
  match fuel, items with
  | 0, _ => unsupported "6.7.11" 21
  | _, [] => return (found, most)
  | fuel + 1, item :: rest =>
    let (profile, tags) := (← profile, ← tags)
    let most (path : List Current) : Nat := max most ((path.getLast?.map (·.next)).getD 0)
    -- What the initializer is for, when it is known: the part, and the objects around it.
    let place : Option (Part × List Current) ← match item.designators with
      | [] =>
        match path with
        | [] => refuse "6.7.11" 3
        | own :: outer =>
          match ← partAt own own.next with
          | some part => pure (some (part, { own with next := own.next + 1 } :: outer))
          -- This one is full: the next one is a part of what is around it.
          | none => if outer.isEmpty then refuse "6.7.11" 3 else pure none
      | designators =>
        -- Each list of designators begins at the object in the braces (C23 6.7.11p19).
        let mut path : List Current := [whole]
        let mut part : Option Part := none
        for designator in designators do
          if let some own := part then path := { type := own.type, offset := own.offset } :: path
          match path with
          | own :: outer =>
            let (passed, own) ← designated parts own designator
            path := passed ++ outer
            part := some own
          | [] => unsupported "6.7.11" 19
        match part with
        | some own => pure (some (own, path))
        | none => unsupported "6.7.11" 19
    match place with
    | none => fill parts whole fuel items path.tail found (most path)
    | some (part, path) =>
      let item := { item with designators := [] }
      let add (value : Typed) : Translate (List (Part × Typed) × Nat) :=
        fill parts whole fuel rest path (overridden profile tags found part ++ [(part, value)]) (most path)
      match item.own with
      | .node .initializer _ [.node .bracedInitializer way children] =>
        -- Braces are for this part alone (C23 6.7.11p21/2).
        let initial ← parts.initializer part.type (.node .bracedInitializer way children)
        let own := (initial.parts.zip initial.values).map fun (inner, value) => ({ inner with offset := part.offset + inner.offset, bits := inner.bits <|> (if initial.type.isScalar then part.bits else none) }, value)
        -- What isn't said in them is zero, also where a value stood before.
        let zero : Typed := .constant (zeroValue profile tags part.type) part.type { isRecord := true }
        let hasBefore := found.any fun (before, _) => part.offset ≤ before.offset && before.offset < part.offset + profile.integers.byteBits * ((extent? profile tags part.type).map (·.size)).getD 0
        let own := if own.isEmpty || (hasBefore && !part.type.isScalar) then (part, zero) :: own else own
        fill parts whole fuel rest path (overridden profile tags found part ++ own) (most path)
      | own =>
        if let some token := literalIn own then
          if part.type.isArray && (isCharacterArray part.type) then
            if let some (_, value) ← fromLiteral part.type token then return ← add value
        let typed ← match item.typed with
          | some typed => pure typed
          | none => valueOf (← parts.expression own)
        if part.type.isScalar then add (← initialValue part.type typed)
        else if part.type.isRecord && typed.type.isRecord && tags.compatibleUnqualified part.type typed.type then add typed
        else
          -- Only as many as it has parts are taken from the list (C23 6.7.11p21/3).
          fill parts whole fuel ({ item with typed := some typed } :: rest) ({ type := part.type, offset := part.offset } :: path) found (most path)
where
  isCharacterArray : Ty → Bool
    | .array element _ => match element.unqualified with
      | .integer _ => true
      | _ => false
    | _ => false

/-- C23 6.7.11, 6.7.11p2, 6.7.11p4/1, 6.7.11p4/2, 6.7.11p12/1, 6.7.11p14/2, 6.7.11p23/1, 6.7.11p23/2 -/
def initializerOf (parts : Parts) (type : Ty) (tree : Tree Rule) : Translate Initial := do
  let list (braces : Tree Rule) : List Item := match braces with
    | .node .bracedInitializer _ (_ :: list :: _) => items list
    | _ => []
  -- C23 6.7.11p4
  if type.isFunction || type.isVoid || (!type.isArray && !(← isComplete type)) then refuse "6.7.11" 4
  let braces : Option (Tree Rule) := match tree with
    | .node .initializer _ [.node .bracedInitializer way children] => some (.node .bracedInitializer way children)
    | .node .bracedInitializer .. => some tree
    | _ => none
  match braces with
  | some (.node .bracedInitializer 0 _) =>
    -- C23 6.7.11p4/3
    if let .array _ .unknown := type.unqualified then refuse "6.7.11" 4
    return { type, parts := [], values := [] }
  | some braces =>
    if type.isVariableLength then refuse "6.7.11" 4
    let list := list braces
    match list with
    | [{ designators := [], own := .node .initializer 0 [own], .. }] =>
      if let some token := literalIn own then
        if type.isArray then
          if let .array element _ := type.unqualified then
            if let .integer _ := element then
              if let some (type, value) ← fromLiteral type token then return { type, parts := [{ offset := 0, type }], values := [value] }
    | _ => pure ()
    if type.isScalar then
      match list with
      | [{ designators := [], own := .node .initializer 0 [own], .. }] =>
        let value ← initialValue type (← valueOf (← parts.expression own))
        return { type, parts := [{ offset := 0, type }], values := [value] }
      | _ => undefined "6.7.11" 12
    let whole : Current := { type, offset := 0 }
    let (found, most) ← fill parts whole (2 ^ 30) list [whole] [] 0
    let type : Ty := match type with
      | .array element .unknown => .array element (.known most)
      | type => type
    return { type, parts := found.map (·.1), values := found.map (·.2) }
  | none =>
    if type.isVariableLength then refuse "6.7.11" 4
    if let some token := literalIn tree then
      if type.isArray then
        if let some (type, value) ← fromLiteral type token then return { type, parts := [{ offset := 0, type }], values := [value] }
    let value ← valueOf (← parts.expression tree)
    if type.isScalar then return { type, parts := [{ offset := 0, type }], values := [← initialValue type value] }
    -- C23 6.7.11p14/1, 6.7.11p17
    if type.isRecord && value.type.isRecord && (← tags).compatibleUnqualified type value.type then return { type, parts := [{ offset := 0, type }], values := [{ value with type := type.nonAtomic }] }
    undefined "6.7.11" (if type.isArray then 17 else 14)
where
  items : Tree Rule → List Item
    | .node .initializerList 0 [designation, own] => [{ designators := designators designation, own }]
    | .node .initializerList _ [list, _, designation, own] => items list ++ [{ designators := designators designation, own }]
    | _ => []
  designators : Tree Rule → List (Tree Rule)
    | .node .designation _ [list, _] => designators list
    | .node .designatorList 0 [one] => [one]
    | .node .designatorList _ [list, one] => designators list ++ [one]
    | _ => []

end Translate

end IsoC
