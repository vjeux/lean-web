import IsoC.Headers.Reserved
import IsoC.Conversions
import IsoC.Core

/-!
# A program from several translation units

Phase 8 of translation (C23 5.2.1.2p1/21 to 5.2.1.2p1/23): what two units call by the same name with external linkage is the same object or the same function (C23 6.2.2p2). Each unit has numbers of its own for its types, its objects and its functions, and gets those of the
whole program.
-/

namespace IsoC

namespace Link

/-- The numbers that those of a unit become. -/
structure Numbers where
  records : Nat := 0
  enumerations : Nat := 0
  objects : Array Nat := #[]
  functions : Array Nat := #[]

variable (own : Numbers)

mutual

/-- A type with the numbers of the program. -/
def ofType : Ty → Ty
  | .enumeration number => .enumeration (own.enumerations + number)
  | .record number => .record (own.records + number)
  | .pointer to => .pointer (ofType to)
  | .array element length => .array (ofType element) length
  | .function result parameters isVariadic property => .function (ofType result) (ofParameters parameters) isVariadic property
  | .atomic type => .atomic (ofType type)
  | .qualified qualifiers type => .qualified qualifiers (ofType type)
  | type => type

/-- The same for the types of some parameters. -/
def ofParameters : Parameters → Parameters
  | .nil => .nil
  | .cons first rest => .cons (ofType first) (ofParameters rest)

end

/-- The same for a function. -/
def ofFunction (number : Nat) : Nat := own.functions.getD number number

/-- The same for an object. -/
def ofObject : ObjectId → ObjectId
  | .static number => .static (own.objects.getD number number)
  | other => other

/-- The same for a part of an object. -/
def ofPart (part : Part) : Part := { part with type := ofType own part.type }

/-- The same for a pointer. -/
def ofPointer (pointer : Pointer) : Pointer :=
  match pointer.origin with
  | .function number => { pointer with origin := .function (ofFunction own number) }
  | _ => pointer

/-- The same for a value. -/
def ofValue : Value → Value
  | .pointer pointer => .pointer (ofPointer own pointer)
  | .bytes all => .bytes (all.map fun byte => match byte with | .pointer pointer number => .pointer (ofPointer own pointer) number | byte => byte)
  | value => value

/-- The same for an operand. -/
def ofOperand : Operand → Operand
  | .value value => .value (ofValue own value)
  | .function number => .function (ofFunction own number)
  | operand => operand

/-- The same for an operator. -/
def ofOperator : Operator → Operator
  | .object object type => .object (ofObject own object) (ofType own type)
  | .function number type => .function (ofFunction own number) (ofType own type)
  | .indirect type => .indirect (ofType own type)
  | .member part isFlexible padding location => .member (ofPart own part) isFlexible padding location
  | .part part => .part (ofPart own part)
  | .keep type => .keep (ofType own type)
  | .load type => .load (ofType own type)
  | .address type => .address (ofType own type)
  | .decay element => .decay (ofType own element)
  | .convert from_ to pragmas => .convert (ofType own from_) (ofType own to) pragmas
  | .unary operator type => .unary operator (ofType own type)
  | .binary operator type pragmas => .binary operator (ofType own type) pragmas
  | .fused type a b pragmas => .fused (ofType own type) a b pragmas
  | .advance isBack element => .advance isBack (ofType own element)
  | .distance element => .distance (ofType own element)
  | .assign type source => .assign (ofType own type) (source.map (ofType own))
  | .agree a b => .agree (ofType own a) (ofType own b)
  | .update type operation isOld pragmas =>
    .update (ofType own type) (match operation with | .arithmetic operator common => .arithmetic operator (ofType own common) | .advance isBack element => .advance isBack (ofType own element)) isOld pragmas
  | .call type more pragmas passed => .call (ofType own type) (more.map (ofType own)) pragmas (passed.map (·.map (ofType own)))
  | .initialize object type parts => .initialize (ofObject own object) (ofType own type) (parts.map (ofPart own))
  | .sizeOf type => .sizeOf (ofType own type)
  | .atomic (.fetch operator element) type => .atomic (.fetch operator (element.map (ofType own))) (ofType own type)
  | .atomic operation type => .atomic operation (ofType own type)
  | operator => operator

mutual

/-- The same for an expression. -/
def ofExpression : Expr → Expr
  | .done operand trace => .done (ofOperand own operand) trace
  | .node operator operands => .node (ofOperator own operator) (ofAll operands)
  | .branch condition a b => .branch (ofExpression condition) (ofExpression a) (ofExpression b)
  | .comma first second => .comma (ofExpression first) (ofExpression second)
  | .after evaluations rest => .after evaluations (ofExpression rest)
  | .waiting evaluations => .waiting evaluations

/-- The same for some expressions. -/
def ofAll : List Expr → List Expr
  | [] => []
  | first :: rest => ofExpression first :: ofAll rest

end

mutual

/-- The same for a statement. -/
def ofStatement : Statement → Statement
  | .expression value => .expression (ofExpression own value)
  | .atLeast parameter element count => .atLeast parameter (ofType own element) (ofExpression own count)
  | .block number objects body => .block number objects (ofStatements body)
  | .if_ condition a b => .if_ (ofExpression own condition) (ofStatement a) (ofStatement b)
  | .loop isAfter condition step body mayEnd => .loop isAfter (condition.map (ofExpression own)) (step.map (ofExpression own)) (ofStatement body) mayEnd
  | .switch value cases default body => .switch (ofExpression own value) cases default (ofStatement body)
  | .label number body => .label number (ofStatement body)
  | .return_ value => .return_ (value.map (ofExpression own))
  | statement => statement

/-- The same for some statements. -/
def ofStatements : List Statement → List Statement
  | [] => []
  | first :: rest => ofStatement first :: ofStatements rest

end

/-- The same for a member. -/
def ofMember (member : Member) : Member := { member with type := ofType own member.type }

end Link

/-! ## What is done with an object

Two units can declare an object with types that aren't compatible. With Annex L it is another thing then whether something is stored there (C23 L.2p2/3).
-/

namespace Link

mutual

/-- Whether an expression does anything with an object but to read it: something could be stored there then. `isRead` is whether only what a place has is wanted. -/
def changes (number : Nat) (isRead : Bool) : Expr → Bool
  | .node (.object (.static own) _) _ => own = number && !isRead
  | .node (.load _) [place] => changes number true place
  | .node (.member ..) [place] | .node (.indirect _) [place] | .node (.address _) [place] | .node (.decay _) [place] => changes number isRead place
  | .node (.advance ..) [pointer, count] => changes number isRead pointer || changes number false count
  | .node _ operands => changesAny number operands
  | .branch condition a b => changes number false condition || changes number isRead a || changes number isRead b
  | .comma first second => changes number false first || changes number isRead second
  | .after _ rest => changes number isRead rest
  | _ => false

/-- The same for some expressions. -/
def changesAny (number : Nat) : List Expr → Bool
  | [] => false
  | first :: rest => changes number false first || changesAny number rest

end

mutual

/-- The same for a statement. -/
def isChangedBy (number : Nat) : Statement → Bool
  | .expression own | .atLeast _ _ own => changes number false own
  | .block _ _ body => isChangedByAny number body
  | .if_ condition a b => changes number false condition || isChangedBy number a || isChangedBy number b
  | .loop _ condition step body _ => condition.any (changes number false) || step.any (changes number false) || isChangedBy number body
  | .switch value _ _ body => changes number false value || isChangedBy number body
  | .label _ body => isChangedBy number body
  | .return_ value => value.any (changes number false)
  | _ => false

/-- The same for some statements. -/
def isChangedByAny (number : Nat) : List Statement → Bool
  | [] => false
  | first :: rest => isChangedBy number first || isChangedByAny number rest

end

/-- The same for everything that some functions and some initializers do. -/
def isChanged (functions : Array Function) (objects : Array StaticObject) (number : Nat) : Bool :=
  functions.any (fun own => own.body.any (isChangedBy number) || own.sizes.any (changes number false)) || objects.any fun own => own.initializer.any (changes number false)

end Link

/-- One unit more. Two definitions of a name with external linkage leave the program without a meaning (C23 6.9.1p5/2), and so do two declarations whose types aren't compatible (C23 6.2.7p2) or that ask for different alignments (C23
6.7.6p8/3, 5.2.1.1p1/7, 5.2.1.2p1/21, 6.2.2p2/1). -/
def Program.join (profile : Profile) (all unit : Program) : Except Stop Program := do
  let records := all.tags.records.size
  let enumerations := all.tags.enumerations.size
  let front : Link.Numbers := { records, enumerations }
  let tags : Tags :=
    { records := all.tags.records ++ unit.tags.records.map fun own => { own with members := own.members.map (·.map (Link.ofMember front)) }
      enumerations := all.tags.enumerations ++ unit.tags.enumerations }
  -- C23 L.2p2/3, L.2p2/4
  let agree (a b : Ty) (isCritical : Bool) : Except Stop Ty := if tags.compatible a b then .ok (compositeOf profile tags a b) else throw (.undefined ⟨"6.2.7", 2⟩ isCritical)
  let changed (own other : Nat) : Bool := Link.isChanged unit.functions unit.objects own || Link.isChanged all.functions all.objects other
  -- Which one each function and each object is.
  let mut functions := all.functions
  let mut numbers : Array Nat := #[]
  let mut inlines : List (Nat × Nat) := []
  for (own, number) in unit.functions.zipIdx do
    let type := Link.ofType front own.type
    let found := if own.linkage = .external then functions.findIdx? fun other => other.linkage = .external && other.name = own.name && !other.isInline else none
    if own.linkage = .external then
      if let some other := all.objects.findIdx? fun other => other.linkage = .external && other.name = own.name then throw (.undefined ⟨"6.2.7", 2⟩ (own.isUsed || Link.isChanged all.functions all.objects other))
    match found with
    | none =>
      numbers := numbers.push functions.size
      -- An inline definition is beside the function that the name is for (C23 6.7.5p7/4).
      if own.isInline then
        functions := functions.push { own with type, body := none, isInline := false }
        inlines := (number, functions.size) :: inlines
        functions := functions.push { own with type }
      else functions := functions.push { own with type }
    | some other =>
      numbers := numbers.push other
      let some before := functions[other]? | unsupported "5.2.1.2" 1
      let type ← agree before.type type (before.isUsed || own.isUsed)
      -- C23 6.7.13.7p3/2
      if before.isNoReturn ≠ own.isNoReturn then undefined "6.7.13.7" 3
      let (isUsed, hasSpecifier) := (before.isUsed || own.isUsed, before.hasSpecifier || own.hasSpecifier)
      if own.isInline then
        functions := functions.setIfInBounds other { before with type, isUsed, hasSpecifier }
        inlines := (number, functions.size) :: inlines
        functions := functions.push { own with type }
      else
        if own.body.isSome && before.body.isSome then undefined "6.9.1" 5
        functions := functions.setIfInBounds other (if own.body.isSome then { own with type, isUsed, hasSpecifier, inlines := before.inlines } else { before with type, isUsed, hasSpecifier })
  let mut objects := all.objects
  let mut places : Array Nat := #[]
  for (own, number) in unit.objects.zipIdx do
    let type := Link.ofType front own.type
    let found := if own.linkage = .external then objects.findIdx? fun other => other.linkage = .external && other.name = own.name else none
    if own.linkage = .external then
      if let some other := all.functions.find? fun other => other.linkage = .external && other.name = own.name then throw (.undefined ⟨"6.2.7", 2⟩ (other.isUsed || Link.isChanged unit.functions unit.objects number))
    match found with
    | none =>
      places := places.push objects.size
      objects := objects.push { own with type }
    | some other =>
      places := places.push other
      let some before := objects[other]? | unsupported "5.2.1.2" 1
      let type ← agree before.type type (changed number other)
      if own.isDefined && before.isDefined then undefined "6.9.1" 5
      if own.isThread ≠ before.isThread then undefined "6.7.2" 3
      if own.alignment.isSome && before.alignment.isSome && own.alignment ≠ before.alignment then undefined "6.7.6" 8
      -- What the object is the definition says.
      objects := objects.setIfInBounds other (if own.isDefined then { own with type } else { before with type := if before.isDefined then before.type else type })
  let final : Link.Numbers := { records, enumerations, functions := numbers, objects := places }
  -- The bodies and the initializers of this unit, with the new numbers.
  for (own, number) in unit.functions.zipIdx do
    if own.body.isSome then
      let here := (inlines.lookup number).getD (numbers.getD number 0)
      functions := functions.modify here fun function => { function with
        objects := own.objects.map fun object => { object with type := Link.ofType final object.type }
        sizes := own.sizes.map (Link.ofExpression final), body := own.body.map (Link.ofStatement final), unit := own.unit, isStateful := own.isStateful, accesses := own.accesses }
  for (number, inline) in inlines do
    let here := numbers.getD number 0
    let unit := ((unit.functions[number]?).map (·.unit)).getD 0
    functions := functions.modify here fun function => { function with inlines := (unit, inline) :: function.inlines }
  for (own, number) in unit.objects.zipIdx do
    if own.isDefined || own.isLiteral then
      objects := objects.modify (places.getD number 0) fun object => { object with initializer := own.initializer.map (Link.ofExpression final), owner := own.owner.map fun number => (inlines.lookup number).getD (numbers.getD number 0) }
  return { tags, objects, functions, hasProperties := all.hasProperties || unit.hasProperties }

/-- All units of a program, in their order. -/
def Program.link (profile : Profile) (units : List Program) : Except Stop Program := do
  let all ← units.foldlM (Program.join profile) {}
  -- A program that uses one function of Annex K has none of its own with such a name (C23 K.3.1.2p2/1, K.3.1.2p2/2).
  let isOfAnnexK (linkage : Linkage) (name : String) : Bool := linkage = .external && Headers.functionsOfAnnexK.contains name
  let isUsing := profile.library.hasBounds && all.functions.any fun own => own.isUsed && own.body.isNone && isOfAnnexK own.linkage own.name
  if isUsing && (all.functions.any (fun own => own.body.isSome && isOfAnnexK own.linkage own.name) || all.objects.any fun own => isOfAnnexK own.linkage own.name) then undefined "K.3.1.2" 2
  return all

end IsoC
