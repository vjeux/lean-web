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

def ofType : Ty → Ty
  | .enumeration number => .enumeration (own.enumerations + number)
  | .record number => .record (own.records + number)
  | .pointer to => .pointer (ofType to)
  | .array element length => .array (ofType element) length
  | .function result parameters isVariadic property => .function (ofType result) (ofParameters parameters) isVariadic property
  | .atomic type => .atomic (ofType type)
  | .qualified qualifiers type => .qualified qualifiers (ofType type)
  | type => type

def ofParameters : Parameters → Parameters
  | .nil => .nil
  | .cons first rest => .cons (ofType first) (ofParameters rest)

end

def ofFunction (number : Nat) : Nat := own.functions.getD number number

def ofObject : ObjectId → ObjectId
  | .static number => .static (own.objects.getD number number)
  | other => other

def ofPart (part : Part) : Part := { part with type := ofType own part.type }

def ofPointer (pointer : Pointer) : Pointer :=
  match pointer.origin with
  | .function number => { pointer with origin := .function (ofFunction own number) }
  | _ => pointer

def ofValue : Value → Value
  | .pointer pointer => .pointer (ofPointer own pointer)
  | .bytes all => .bytes (all.map fun byte => match byte with | .pointer pointer number => .pointer (ofPointer own pointer) number | byte => byte)
  | value => value

def ofOperand : Operand → Operand
  | .value value => .value (ofValue own value)
  | .function number => .function (ofFunction own number)
  | operand => operand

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
  | .advance isBack element => .advance isBack (ofType own element)
  | .distance element => .distance (ofType own element)
  | .assign type => .assign (ofType own type)
  | .update type operation isOld pragmas =>
    .update (ofType own type) (match operation with | .arithmetic operator common => .arithmetic operator (ofType own common) | .advance isBack element => .advance isBack (ofType own element)) isOld pragmas
  | .call type more pragmas => .call (ofType own type) (more.map (ofType own)) pragmas
  | .initialize object type parts => .initialize (ofObject own object) (ofType own type) (parts.map (ofPart own))
  | .sizeOf type => .sizeOf (ofType own type)
  | .atomic (.fetch operator element) type => .atomic (.fetch operator (element.map (ofType own))) (ofType own type)
  | .atomic operation type => .atomic operation (ofType own type)
  | operator => operator

mutual

def ofExpression : Expr → Expr
  | .done operand trace => .done (ofOperand own operand) trace
  | .node operator operands => .node (ofOperator own operator) (ofAll operands)
  | .branch condition a b => .branch (ofExpression condition) (ofExpression a) (ofExpression b)
  | .comma first second => .comma (ofExpression first) (ofExpression second)
  | .after evaluations rest => .after evaluations (ofExpression rest)
  | .waiting evaluations => .waiting evaluations

def ofAll : List Expr → List Expr
  | [] => []
  | first :: rest => ofExpression first :: ofAll rest

end

mutual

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

def ofStatements : List Statement → List Statement
  | [] => []
  | first :: rest => ofStatement first :: ofStatements rest

end

def ofMember (member : Member) : Member := { member with type := ofType own member.type }

end Link

/-- One unit more. Two definitions of a name with external linkage leave the program without a meaning (C23 6.9.1p5/2), and so do two declarations whose types aren't compatible (C23 6.2.7p2) or that ask for different alignments (C23 6.7.6p8/3). -/
def Program.join (profile : Profile) (all unit : Program) : Except Stop Program := do
  let records := all.tags.records.size
  let enumerations := all.tags.enumerations.size
  let front : Link.Numbers := { records, enumerations }
  let tags : Tags :=
    { records := all.tags.records ++ unit.tags.records.map fun own => { own with members := own.members.map (·.map (Link.ofMember front)) }
      enumerations := all.tags.enumerations ++ unit.tags.enumerations }
  let agree (a b : Ty) : Except Stop Ty := if tags.compatible a b then .ok (compositeOf profile tags a b) else undefined "6.2.7" 2
  -- Which one each function and each object is.
  let mut functions := all.functions
  let mut numbers : Array Nat := #[]
  let mut inlines : List (Nat × Nat) := []
  for (own, number) in unit.functions.zipIdx do
    let type := Link.ofType front own.type
    let found := if own.linkage = .external then functions.findIdx? fun other => other.linkage = .external && other.name = own.name && !other.isInline else none
    if own.linkage = .external && all.objects.any (fun other => other.linkage = .external && other.name = own.name) then undefined "6.2.7" 2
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
      let type ← agree before.type type
      if own.isInline then
        functions := functions.setIfInBounds other { before with type }
        inlines := (number, functions.size) :: inlines
        functions := functions.push { own with type }
      else
        if own.body.isSome && before.body.isSome then undefined "6.9.1" 5
        let isNoReturn := before.isNoReturn || own.isNoReturn
        functions := functions.setIfInBounds other (if own.body.isSome then { own with type, isNoReturn, inlines := before.inlines } else { before with type, isNoReturn })
  let mut objects := all.objects
  let mut places : Array Nat := #[]
  for own in unit.objects do
    let type := Link.ofType front own.type
    let found := if own.linkage = .external then objects.findIdx? fun other => other.linkage = .external && other.name = own.name else none
    if own.linkage = .external && all.functions.any (fun other => other.linkage = .external && other.name = own.name) then undefined "6.2.7" 2
    match found with
    | none =>
      places := places.push objects.size
      objects := objects.push { own with type }
    | some other =>
      places := places.push other
      let some before := objects[other]? | unsupported "5.2.1.2" 1
      let type ← agree before.type type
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
        sizes := own.sizes.map (Link.ofExpression final), body := own.body.map (Link.ofStatement final), unit := own.unit, isStateful := own.isStateful }
  for (number, inline) in inlines do
    let here := numbers.getD number 0
    let unit := ((unit.functions[number]?).map (·.unit)).getD 0
    functions := functions.modify here fun function => { function with inlines := (unit, inline) :: function.inlines }
  for (own, number) in unit.objects.zipIdx do
    if own.isDefined || own.isLiteral then
      objects := objects.modify (places.getD number 0) fun object => { object with initializer := own.initializer.map (Link.ofExpression final), owner := own.owner.map fun number => (inlines.lookup number).getD (numbers.getD number 0) }
  return { tags, objects, functions, hasProperties := all.hasProperties || unit.hasProperties }

/-- All units of a program, in their order. -/
def Program.link (profile : Profile) (units : List Program) : Except Stop Program :=
  units.foldlM (Program.join profile) {}

end IsoC
