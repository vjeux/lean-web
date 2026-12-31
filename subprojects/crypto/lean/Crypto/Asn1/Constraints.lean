import Crypto.Asn1.Values
import Crypto.Asn1.Regex

/-!
# Constraints

Which values of a type a constraint lets through (X.680, 49 to 52; X.682, 8 to 11). An answer has two parts: whether a value is in the root
of the constrained type, and whether it is in it at all, with what was added behind an extension marker (X.680, 50.4, 50.5 and 52).

Constraints on one type come one after the other (X.680, 3.8.69): each has the root of the one before as its parent, and the last one alone says
what can be added (X.680, 50.11).

A comment names a sentence of the texts by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-- What a set says about a value: whether it is in its root, whether it is in it at all, and whether the set can get more (X.680, 50.4). -/
structure Answer where
  inRoot : Bool
  isIn : Bool
  isExtensible : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- The same for a set that can't get more. -/
def Answer.of (own : Bool) : Answer := ⟨own, own, false⟩

/-- In one set or the other one (X.680, 50.2 b, 50.4 b and 50.5). -/
def Answer.union (a b : Answer) : Answer :=
  ⟨a.inRoot || b.inRoot, a.isIn || b.isIn, a.isExtensible || b.isExtensible⟩

/-- In both (X.680, 50.2 c, 50.4 c and 50.5). -/
def Answer.intersection (a b : Answer) : Answer :=
  ⟨a.inRoot && b.inRoot, a.isIn && b.isIn, a.isExtensible || b.isExtensible⟩

/-- In the first one and not in the second, which counts with all it has where the first can get more (X.680, 50.2 d, 50.4 d and 50.5). -/
def Answer.except (a b : Answer) : Answer :=
  let root := a.inRoot && !b.inRoot
  ⟨root, root || a.isExtensible && a.isIn && !b.isIn, a.isExtensible⟩

/-- What is before an extension marker with what is behind it, where all counts as added that is not in the root (X.680, 50.1, sentence 26, and 50.5). -/
def Answer.marked (root more : Answer) : Answer :=
  ⟨root.inRoot, root.isIn || more.isIn, true⟩

/-- What a constraint says behind others: only what is in their root can be in it (X.680, 50.8 and 50.11), but where `keepsAdded` lets what a type has got itself stay. -/
def Answer.behind (before own : Answer) (keepsAdded : Bool := false) : Answer :=
  ⟨before.inRoot && own.inRoot, (before.inRoot || keepsAdded && before.isIn) && own.isIn, own.isExtensible⟩

/-! ## What the lines of Tables 11 and 12 are about -/

/-- The kinds of elements in the order of the columns of Table 11 (X.680, 51.1). -/
inductive Element where
  | value | contained | range | size | alphabet | type | inner | pattern
deriving Repr, DecidableEq, Inhabited

/-- The line of Table 11 that a type has, by its production; Table 12 has one line for all types of time (X.680, 51.1). -/
def Kind.line (own : Kind) : String :=
  match own with
  | .useful name => name
  | .open_ => "OpenType"
  | _ => if own.isTime then "TimeType" else own.production

/-- The column of Table 11 that an element has (X.680, 51.1). -/
def Element.column : Element → Nat
  | .value => 0
  | .contained => 1
  | .range => 2
  | .size => 3
  | .alphabet => 4
  | .type => 5
  | .inner => 6
  | .pattern => 7

/-- The types of strings in whose alphabet a range can stand (X.680, 51.1, note a to Table 11; 51.4.2, sentence 2). -/
def rangeStrings : List String :=
  ["BMPString", "IA5String", "NumericString", "PrintableString", "VisibleString", "UTF8String", "UniversalString"]

/-- The columns of Table 12 that an element has: a value, a type, settings, ranges of durations, of points and of recurrences, and inner types (X.680, 51.1). Settings stand
in a time's constraint only, and are looked at there (`wrongElements`). -/
def Element.columnsOfTime : Element → List Nat
  | .value => [0]
  | .contained => [1]
  | .range => [3, 4, 5]
  | .inner => [6]
  | _ => []

/-- Whether an element can be used on a type by a line of Table 11, and for the types of time by the one line of Table 12 (X.680, 51.1). A range over characters stands in an alphabet only (X.680, 51.1, sentence 34; 51.4.2, sentence 2). -/
def Kind.allowsOn (own : Kind) (line : String) (element : Element) (isInAlphabet : Bool) : Bool :=
  if own.isTime then
    let has := (Gen.applicableToTime.lookup line).getD []
    !element.columnsOfTime.isEmpty && element.columnsOfTime.all fun column => has[column]?.getD false
  else
    let isRange := match own with
      | .string name => isInAlphabet && rangeStrings.contains name
      | _ => true
    ((((Gen.applicable.lookup line).getD [])[element.column]?).getD false) && (element != .range || isRange)

/-- Whether an element can be used on a type where it is written: a field of a class has the line of fields, whatever its type is, and INSTANCE OF
its own (X.680, 51.1, Table 11). -/
def Form.allows (own : Form) (element : Element) (isInAlphabet : Bool) : Bool :=
  let isField := own.builtin == "ObjectClassFieldType" && !(own.kind matches .open_) && own.inherited ≤ own.constraints.length
  let line := if isField || own.builtin == "InstanceOfType" then own.builtin else own.kind.line
  own.kind.allowsOn line element isInAlphabet

/-! ## Sizes and values -/

/-- How long a value is: bits, octets, characters or values, by its type (X.680, 51.5.2 and 51.5.4). -/
def Val.size? : Val → Option Nat
  | .bits own => some own.length
  | .octets own => some own.size
  | .string own => some own.length
  | .list own | .bag own => some own.length
  | _ => none

/-- The end of a range, or none where it goes as far as the parent does (X.680, 51.4.4). -/
abbrev End := Option (Val × Bool)

/-- Whether one value comes before another one, or is the same, for the types that have an order: whole numbers, real numbers (X.680, 51.4.2), and
characters by their numbers (X.680, 43.3). -/
def Val.isUpTo? : Val → Val → Option Bool
  | .integer a, .integer b => some (a ≤ b)
  | .real a, .real b => a.isUpTo? b
  | .string [a], .string [b] => some (a ≤ b)
  | _, _ => none

/-- Whether a value is in a range whose ends are closed or open (X.680, 51.4.2 and 51.4.3). -/
def inRange (low high : End) (own : Val) : Option Bool := do
  let above ← match low with
    | none => some true
    | some (end_, isOpen) => return ← (do
        let isUp ← end_.isUpTo? own
        let below ← match high with
          | none => some true
          | some (top, isTopOpen) => (own.isUpTo? top).map fun is => is && !(isTopOpen && own.same top)
        return isUp && !(isOpen && own.same end_) && below)
  match high with
  | none => some above
  | some (top, isTopOpen) => (own.isUpTo? top).map fun is => is && !(isTopOpen && own.same top)

/-- A duration as a sequence of its components and of the digits behind its decimal sign, for the constraints on them (X.680, 38.4.4.1 to
38.4.4.3). -/
def durationValue (own : Duration) : Val :=
  let part (name : String) (n : Option Nat) : List (String × Val) := (n.map fun n => (name, Val.integer n)).toList
  .components (part "years" own.years ++ part "months" own.months ++ part "weeks" own.weeks ++ part "days" own.days ++ part "hours" own.hours ++
    part "minutes" own.minutes ++ part "seconds" own.seconds ++
    if own.fraction.isEmpty then [] else [("fractional-part", .components
      [("number-of-digits", .integer own.fraction.length), ("fractional-value", .integer (own.fraction.foldl (fun n d => 10 * n + d) 0 : Nat))])])

/-- That sequence as the text defines it, with small letters in its name, for one of capital letters could be a class (X.681, 7.1). -/
def durationType : Option Ty :=
  match readTokens "TypeAssignment" (tokensOf (.name "Duration-Equivalent" :: Gen.durationEquivalent.drop 1)) with
  | .ok tree => (tree.part? "Type").bind fun tree => typeOf tree.fuel tree
  | .error _ => none

/-- A number of REAL as a value of the sequence that stands for it; the special values and both zeros have none (X.680, 21.4 and 21.5). -/
def realValue? : Real → Option Val
  | .binary m e => some (.components [("mantissa", .integer m), ("base", .integer 2), ("exponent", .integer e)])
  | .decimal m e => some (.components [("mantissa", .integer m), ("base", .integer 10), ("exponent", .integer e)])
  | _ => none

/-- That sequence as the text defines it (X.680, 21.5). -/
def realType : Option Ty := associated Gen.associatedReal

/-- The constructions around a value as far as they are written in one type, the innermost first, for the references that begin with `@` (X.682,
10.10 and 10.13). Each is a value with its type. A value of `.null` with the type of an open type stands for what is around the outermost one and not
there: a default, which is asked without the type that it is in. -/
abbrev Around := List (Val × Form)

/-- What stands for the constructions around a default, which are not there when it is asked. -/
def Around.outside : Val × Form := (.null, { kind := .open_, tags := [], builtin := "outside" })

/-- The construction at which a reference with `@` begins: without a point behind it the outermost set, sequence or choice (X.682, 10.10 a), and
with one the innermost set or sequence, or so many levels above that as there are more points (X.682, 10.10 b). -/
def Around.start? (own : Around) : (level : Option Nat) → Option (Val × Form)
  | none => if own.getLast?.any (·.2.builtin == "outside") then none
    else own.reverse.find? fun (_, type) => (type.kind matches .sequence _ | .set _ | .choice _)
  | some n => (own.dropWhile fun (_, type) => !(type.kind matches .sequence _ | .set _))[n]?

/-- The value of a component that is `path` below a value, with its type: none where it is not there. -/
def valueAt (spec : Spec) : (fuel : Nat) → Val → Form → List String → Result (Option (Val × Form))
  | 0, _, _, _ => circle
  | _, own, type, [] => .ok (some (own, type))
  | fuel + 1, own, type, name :: more => do
    match type.kind with
    | .sequence members | .set members | .choice members =>
      let some one := members.all.find? (·.name == name) | throw ⟨"X.682, 10.9", s!"`{name}` is no component"⟩
      match own.component? name with
      | some inner => valueAt spec fuel inner (← componentForm spec fuel one) more
      | none => return none
    | _ => throw ⟨"X.682, 10.8", "this has no components"⟩

/-! ## Associated tables -/

/-- A row of the table that a set of objects is (X.681, 13.1): what stands in some of its columns, by the names of these. A cell that is not
here is empty. A class can link to itself, so that a table has columns without end: only the ones that somebody asks for are here. -/
structure Row where
  cells : List (List String × Class × Setting)
deriving Inhabited

/-- The class of whose fields a type is one (X.682, 10.2). -/
def Form.classOf (own : Form) (spec : Spec) (fuel : Nat) : Result Class :=
  match own.class_, own.field with
  | some class_, _ => .ok class_
  | none, (place, .field name arguments _) => classNamed spec fuel place name arguments
  | none, _ => .error ⟨"X.682, 10.1", "a table is not for this type"⟩

/-- Whether what stands between braces on a field of a class is a table: always when it can be a set of objects, and else unless it is a value of the type (X.681, 14.3,
sentences 2 and 3). -/
def Form.isTable (own : Form) (spec : Spec) (fuel : Nat) (scope : Scope) (written : Written) : Bool :=
  if !(own.builtin == "ObjectClassFieldType" || own.builtin == "InstanceOfType") || !written.head?.any (·.item == .sign "{") then false
  else match (do objectsOf spec fuel scope (← own.classOf spec fuel) written) with
    | .ok _ => true
    | .error _ => own.kind.isOpenKind || !(valueOf spec fuel scope { own with constraints := [] } written).isOk

/-- The rows that an object gives, with the columns that are asked for (X.681, 13.3 and 13.4): one at first, with the settings of its own fields.
For a link that is used it gives way to a row for each row of the table of what the link has, an object or a set of objects. -/
def rowsOf (spec : Spec) : (fuel : Nat) → (columns : List (List String)) → Object → Result (List Row)
  | 0, _, _ => circle
  | fuel + 1, columns, own => do
    let cells := columns.filterMap fun path => match path with
      | [name] => (own.setting? name).map fun setting => (path, own.of, setting)
      | _ => none
    let links := (columns.filterMap fun
      | name :: _ :: _ => some name
      | _ => none).eraseDups
    links.foldlM (init := [⟨cells⟩]) fun rows link => do
      let below := columns.filterMap fun
        | name :: rest => if name == link && !rest.isEmpty then some rest else none
        | [] => none
      let inside ← match own.of.field? link, own.setting? link with
        | some (.object _ class_ _), some (.written place written) => do
          rowsOf spec fuel below (← objectOf spec spec.fuel place (← classNamed spec spec.fuel own.of.scope class_ none) "" written)
        | some (.objectSet _ class_ _), some (.written place written) => do
          let all ← objectsOf spec spec.fuel place (← classNamed spec spec.fuel own.of.scope class_ none) written
          pure (← all.all.mapM (rowsOf spec fuel below)).flatten
        | some (.object ..), none | some (.objectSet ..), none => pure [⟨[]⟩]
        | _, _ => throw ⟨"X.681, 9.14", s!"`&{link}` is no link"⟩
      return rows.flatMap fun row => inside.map fun other =>
        ⟨row.cells ++ other.cells.map fun (path, of, setting) => (link :: path, of, setting)⟩

/-- What a row has in a column. -/
def Row.cell? (own : Row) (path : List String) : Option (Class × Setting) :=
  own.cells.lookup path

/-- A column with that of the field that says its type, where another field does (X.681, 9.8 and 9.10). -/
def withGovernor (spec : Spec) (of : Class) (column : List String) : List (List String) := match fieldAt spec spec.fuel of column with
  | .ok (_, .variableValue _ link _) | .ok (_, .variableValueSet _ link _) => [column, column.dropLast ++ link]
  | _ => [column]

/-- What a cell of a table lets through (X.682, 10.6 and 10.19): nothing, the values of a type, one value, or a set of them, which is the last constraint on its type. A value whose
type another field has comes with that type (X.681, 14.2), and is looked at without it. -/
inductive Cell where
  | empty
  | type (place : Scope) (own : Ty)
  | value (own : Val) (isVariable : Bool)
  | set (own : Form) (isVariable : Bool)

/-- What stands in a column of a row, by what kind of field that is (X.681, 9.5 to 9.10 and 13.3). -/
def Row.read (own : Row) (spec : Spec) (path : List String) : Result Cell := do
  let some (of, setting) := own.cell? path | return .empty
  -- What a field of the same object has as its type (X.681, 9.8 and 9.10).
  let governor (link : List String) : Result Form := match own.cell? (path.dropLast ++ link) with
    | some (_, .type place type) => form spec spec.fuel place type
    | _ => .error ⟨"X.681, 9.8", "the other field has no type"⟩
  let set (place : Scope) (type : Form) (written : Written) : Result Form := do
    let some (root, more) := readValueSet written | throw ⟨"16.7", "this is no set of values"⟩
    return { type with constraints := type.constraints ++ [(place, .mk (.subtype root more) none)] }
  match (path.getLast?).bind of.field?, setting with
  | some (.type ..), .type place type => return .type place type
  | some (.value _ type _ _), .written place written => return .value (← valueOf spec spec.fuel place (← form spec spec.fuel of.scope type) written) false
  | some (.valueSet _ type _), .written place written => return .set (← set place (← form spec spec.fuel of.scope type) written) false
  | some (.variableValue _ link _), .written place written => return .value (← valueOf spec spec.fuel place (← governor link) written) true
  | some (.variableValueSet _ link _), .written place written => return .set (← set place (← governor link) written) true
  | _, _ => throw ⟨"X.681, 14.5", "an object is no value"⟩

mutual
/-- The whole numbers at which the answer of a set can change, with their neighbours: enough to see whether it lets any number through. A type in it brings the numbers of its own
constraints. None where nobody can say it: something can't be read, or one definition leads to the next without end. So what is missing here is never taken for a set without numbers. -/
def numbersIn (spec : Spec) : (fuel : Nat) → Scope → Form → Elements → Option (List Int)
  | 0, _, _, _ => none
  | fuel + 1, scope, type, own =>
    let value (written : Written) : Result Val := valueOf spec spec.fuel scope { type with constraints := [] } written
    let ofType (inner : Ty) : Option (List Int) := (form spec spec.fuel scope inner).toOption.bind (numbersWritten spec fuel)
    let end_ (written : Written) : Option (List Int) := match value written with
      | .ok (.integer n) => some [n - 1, n, n + 1]
      | _ => none
    match own with
    | .one written => match readType written, value written with
      | _, .ok (.integer n) => some [n - 1, n, n + 1]
      | some inner, .error _ => ofType inner
      | _, _ => none
    | .includes inner => ofType inner
    | .range low _ high _ => List.flatten <$> (low.toList ++ high.toList).mapM end_
    | .union a b | .intersection a b | .except a b => do return (← numbersIn spec fuel scope type a) ++ (← numbersIn spec fuel scope type b)
    | .all => some []
    | .size _ | .alphabet _ | .component _ | .components .. | .pattern _ | .settings _ => none

/-- The same for a whole type: those of all of its constraints. One of another kind has no number, whatever its constraints say. -/
def numbersWritten (spec : Spec) : (fuel : Nat) → Form → Option (List Int)
  | 0, _ => none
  | fuel + 1, type =>
    if type.kind matches .integer _ then List.flatten <$> type.constraints.mapM fun (scope, by_) => numbersBy spec fuel scope type by_ else some []

/-- The same for a whole constraint. `({Set})` on a field of a class is a table (X.681, 14.3, sentences 2 and 3). One that needs a parameter of the abstract syntax, one on what
something contains, and one that a comment says let all numbers through (X.683, 10.3; X.680, 50.11, sentence 9). -/
def numbersBy (spec : Spec) : (fuel : Nat) → Scope → Form → Constraint → Option (List Int)
  | 0, _, _, _ => none
  | fuel + 1, scope, type, .mk constraint exception =>
    if isOpen spec.fuel scope ((Constraint.mk constraint exception).written spec.fuel) then some [] else match constraint with
    | .relation set _ => numbersInTable spec fuel scope type set
    | .subtype root more =>
      match root with
      | .one written => if type.isTable spec spec.fuel scope written then numbersInTable spec fuel scope type written else numbersBySet spec fuel scope type root more
      | _ => numbersBySet spec fuel scope type root more
    | .contents .. | .user _ => some []

def numbersBySet (spec : Spec) : (fuel : Nat) → Scope → Form → Elements → Option (Option Elements) → Option (List Int)
  | 0, _, _, _, _ => none
  | fuel + 1, scope, type, root, more => do
    let own ← numbersIn spec fuel scope type root
    match more with
    | some (some more) => return own ++ (← numbersIn spec fuel scope type more)
    | _ => return own

/-- The whole numbers at which the answer of a table can change: those of each cell in the column of a type (X.681, 15.7 and 15.8). -/
def numbersInTable (spec : Spec) : (fuel : Nat) → Scope → Form → Written → Option (List Int)
  | 0, _, _, _ => none
  | fuel + 1, scope, type, set => do
    let (_, _, path) ← type.field?
    let rows ← (do
      let class_ ← type.classOf spec spec.fuel
      let objects ← objectsOf spec spec.fuel scope class_ set
      return (← objects.all.mapM (rowsOf spec spec.fuel (withGovernor spec class_ path))).flatten : Result (List Row)).toOption
    List.flatten <$> rows.mapM fun row => match row.read spec path with
      | .ok .empty => some []
      | .ok (.value (.integer n) _) => some [n - 1, n, n + 1]
      | .ok (.value ..) => some []
      | .ok (.type place inner) => (form spec spec.fuel place inner).toOption.bind (numbersWritten spec fuel)
      | .ok (.set inner _) => numbersWritten spec fuel inner
      | .error _ => none
end

/-- The sizes at which the answer of a type's constraints can change, with their neighbours, also those of the types in them. None where nobody can say it: something can't be read, or one
definition leads to the next without end. -/
def sizesWritten (spec : Spec) : (fuel : Nat) → Form → Option (List Nat)
  | 0, _ => none
  | fuel + 1, type => List.flatten <$> type.constraints.mapM fun (scope, .mk constraint exception) =>
    if isOpen spec.fuel scope ((Constraint.mk constraint exception).written spec.fuel) then some [] else match constraint with
    | .subtype root more => do
      let own ← inElements fuel scope type root
      match more with
      | some (some more) => return own ++ (← inElements fuel scope type more)
      | _ => return own
    -- In a table each value has the size that it has.
    | .relation .. | .contents .. | .user _ => some []
where
  inElements : (fuel : Nat) → Scope → Form → Elements → Option (List Nat)
    | 0, _, _, _ => none
    | fuel + 1, scope, type, own =>
      let ofType (inner : Ty) : Option (List Nat) := (form spec spec.fuel scope inner).toOption.bind (sizesWritten spec fuel)
      match own with
      | .size by_ =>
        let sizes : Form := { kind := .integer [], tags := [], builtin := "IntegerType", constraints := [(scope, by_)] }
        (numbersWritten spec spec.fuel sizes).map (·.filterMap fun (n : Int) => if 0 ≤ n then some n.toNat else none)
      | .includes inner => ofType inner
      | .one written =>
        if type.kind matches .open_ then some []
        else match readType written, valueOf spec spec.fuel scope { type with constraints := [] } written with
          | _, .ok _ => some []
          | some inner, .error _ => ofType inner
          | none, .error _ => none
      | .union a b | .intersection a b | .except a b => do return (← inElements fuel scope type a) ++ (← inElements fuel scope type b)
      -- No other element says how long a value is.
      | .all | .range .. | .alphabet _ | .component _ | .components .. | .pattern _ | .settings _ => some []

/-- Whether a set is made of constraints on the components of a type alone, which change nothing in what the type can get (X.680, 52.6, note). -/
def Elements.isInner : Elements → Bool
  | .component _ | .components .. => true
  | .union a b | .intersection a b | .except a b => a.isInner && b.isInner
  | _ => false

/-- Whether a value is in the root of a type for all that the type itself says: an enumeration, a choice, a sequence and a set are extensible, too, and what was added to them is
not in their root (X.680, 3.8.39, 3.8.41 and 50.8). An added component with its default is as if it weren't there (X.680, 25.12). -/
def isInOwnRoot (spec : Spec) (fuel : Nat) (kind : Kind) (own : Val) : Result Bool :=
  match kind, own with
  | .enumerated root (some _), .enumerated name => return (root.lookup name).isSome
  | .choice members, .choice name _ => return members.more.isNone || members.root.any (·.name == name)
  | .sequence members, .components all | .set members, .components all =>
    if members.more.isNone then return true
    else all.allM fun (name, value) =>
      if members.root.any (·.name == name) then return true
      else match members.added.find? (·.name == name) with
        | some one => match one.presence with
          | .default written => do return (← valueOf spec fuel one.scope (← componentForm spec fuel one) written).same value
          | _ => return false
        | none => return false
  | _, .unknown _ => return false
  | _, _ => return true

mutual
/-- Whether a value is in a type with all of its constraints, in the root of what the last one gives or in all of it (X.680, 50.11 and 52.5). `around` are the values that it is
in. Some values stand for strings of several lengths, and are in the type when one of these is, for all of its constraints at once: bits with names, where the zeros at the end
say nothing (X.680, 22.7; X.690, 11.2.2, note 1), and what bits or octets contain, whose length the encoding rules say (X.682, 11.4, sentence 4; `Crypto.Ber.checkRoom`). -/
def permits (spec : Spec) (fuel : Nat) (around : Around) (type : Form) (own : Val) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let least? := match type.kind, own with
      | .bitString (_ :: _), .bits bits => some bits.length
      | _, .containing _ => some 0
      | _, _ => none
    match least? with
    | some least =>
      let some sizes := sizesWritten spec spec.fuel type | circle
      let counts := (least :: sizes.filter (least ≤ ·)).eraseDups
      return (← counts.mapM fun count => permitsAs spec fuel around type own (some count)).foldl .union (.of false)
    | none => permitsAs spec fuel around type own none

/-- The same for one string: a value counts as so many bits, where `count` says it. A constraint on what bits contain, and one that nothing but a comment says, leave the set
as it is (X.680, 50.11, sentence 9). -/
def permitsAs (spec : Spec) (fuel : Nat) (around : Around) (type : Form) (own : Val) (count : Option Nat) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let isOwn ← isInOwnRoot spec spec.fuel type.kind own
    type.constraints.zipIdx.foldlM (init := ⟨isOwn, true, false⟩) fun before ((scope, by_), i) => do
      let .mk constraint _ := by_
      -- What comes before a constraint is its parent (X.680, 3.8.69).
      let parent := { type with constraints := type.constraints.take i }
      -- One that needs a parameter of the abstract syntax takes no value away (X.683, 10.3 and 10.4).
      if isOpen spec.fuel scope (by_.written spec.fuel) then return before
      match constraint with
      | .subtype root more =>
        -- `({Set})` on a field of a class is a table, whatever else it could be (X.681, 14.3, sentences 2 and 3).
        match root with
        | .one written =>
          if type.isTable spec spec.fuel scope written then
            let answer ← inTable spec fuel scope around type written [] own
            return ⟨before.inRoot && answer.inRoot, before.isIn && answer.isIn, before.isExtensible⟩
        | _ => pure ()
        let answer ← inSet spec fuel scope parent false root own count
        let answer ← match more with
          | none => pure answer
          | some none => pure (answer.marked (Answer.of false))
          | some (some more) => do pure (answer.marked (← inSet spec fuel scope parent false more own count))
        -- Only what is in the root before can be in this one (X.680, 50.8 and 50.11).
        -- What a type has got itself stays with it where a constraint is about its components alone (X.680, 52.6).
        return before.behind answer (keepsAdded := !isOwn && root.isInner)
      -- A table keeps what the type can get by its other constraints (X.680, 50.11, sentence 9).
      | .relation set at_ =>
        let answer ← inTable spec fuel scope around type set at_ own
        return ⟨before.inRoot && answer.inRoot, before.isIn && answer.isIn, before.isExtensible⟩
      | .contents .. | .user _ => return before

/-- What a set of values says of a value (X.680, 50.2 and 51). `type` is the parent, which governs what is written in it (X.680, 50.6). -/
def inSet (spec : Spec) (fuel : Nat) (scope : Scope) (type : Form) (isInAlphabet : Bool) (own : Elements) (value : Val) (count : Option Nat) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let parent := { type with constraints := [] }
    let check (element : Element) : Result Unit :=
      if type.allows element isInAlphabet then .ok () else .error ⟨"51.1", s!"this element is not for the type {type.kind.line}"⟩
    let sub (own : Elements) : Result Answer := inSet spec fuel scope type isInAlphabet own value count
    match own with
    | .all => return .of true
    | .union a b => return (← sub a).union (← sub b)
    | .intersection a b => return (← sub a).intersection (← sub b)
    -- All but some: what can be added to those does not matter (X.680, 50.2 a).
    | .except .all b => return (Answer.of true).except (← sub b)
    | .except a b => return (← sub a).except (← sub b)
    -- A value, or a type where that is what the items say (X.680, 51.2, 51.3 and 51.6).
    | .one written =>
      if type.kind matches .open_ then
        check .type
        let some inner := readType written | throw ⟨"51.6.1", "this is no type"⟩
        return .of (← inType spec fuel scope inner value)
      match readType written, valueOf spec spec.fuel scope parent written with
      | _, .ok one => do
        check .value
        -- Zeros at the end say nothing where bits have names (X.680, 22.7).
        return .of (one.same value)
      | some inner, .error _ => do check .contained; contained spec fuel scope type inner value count
      | none, .error why => throw why
    | .includes inner => check .contained; contained spec fuel scope type inner value count
    | .range low isLowOpen high isHighOpen => check .range; inRangeOf spec scope parent low isLowOpen high isHighOpen value
    -- The length is a value of INTEGER (0..MAX) with this constraint (X.680, 51.5.3).
    | .size by_ =>
      check .size
      if !by_.isPlain then throw ⟨"51.5.3", "a size has another constraint than a set of numbers"⟩
      let sizes (n : Nat) : Result Answer :=
        permits spec fuel [] { kind := .integer [], tags := [], builtin := "IntegerType", constraints := [(scope, by_)] } (.integer n)
      match count.orElse fun _ => value.size? with
      | some n => sizes n
      | none => throw ⟨"51.5.2", "this has no size"⟩
    -- Each character is one of a string that the constraint lets through (X.680, 51.7.2 to 51.7.4).
    | .alphabet by_ =>
      check .alphabet
      if !by_.isPlain then throw ⟨"51.7.3", "an alphabet has another constraint than a set of strings"⟩
      match value with
      | .string all =>
        let answers ← all.eraseDups.mapM fun code => inAlphabet spec fuel scope parent by_ code
        return ⟨answers.all (·.inRoot), answers.all (·.isIn), answers.any (·.isExtensible) || by_.isExtensible⟩
      | _ => throw ⟨"51.7.2", "this has no characters"⟩
    | .component by_ =>
      check .inner
      match type.kind, value with
      | .sequenceOf _ place of, .list all | .setOf _ place of, .bag all =>
        let inner ← form spec spec.fuel place of
        let answers ← all.mapM (permits spec fuel [] { inner with constraints := inner.constraints ++ [(scope, by_)] })
        return ⟨answers.all (·.inRoot), answers.all (·.isIn), by_.isExtensible⟩
      | _, _ => throw ⟨"51.8.4", "WITH COMPONENT is not for this type"⟩
    | .components isPartial all =>
      check .inner
      componentsAllowed spec fuel scope type isPartial all value
    | .pattern written =>
      check .pattern
      let .string pattern ← valueOf spec spec.fuel scope { kind := .string "UniversalString", tags := [], builtin := "" } written |
        throw ⟨"51.9.2", "the pattern is no string"⟩
      let named (name : String) : Option (Nat → Bool) := characterNamed spec fuel scope name
      match Regex.read named (pattern.map Char.ofNat), value with
      | some pattern, .string text => return .of (pattern.matches text)
      | none, _ => throw ⟨"A.2", "this is no regular expression"⟩
      | _, _ => throw ⟨"51.9.2", "this is no string"⟩
    | .settings text =>
      if !type.kind.isTime then throw ⟨"51.1", "SETTINGS is not for this type"⟩
      let some settings := readSettings text | throw ⟨"51.10.2", "these are no settings"⟩
      if !areSettings settings then throw ⟨"51.10.3", "these settings can't stand together"⟩
      match value with
      | .time own => return .of (own.has settings)
      | _ => throw ⟨"51.10", "this is no time"⟩

/-- The values of the root of a type that are values of another type's root: both have to come from the same built-in type (X.680, 51.3.2), and what
that one can still get counts for nothing (X.680, 51.3.3 and 52.4). -/
def contained (spec : Spec) (fuel : Nat) (scope : Scope) (type : Form) (inner : Ty) (value : Val) (count : Option Nat) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let inner ← form spec spec.fuel scope inner
    if !(← haveMappings spec spec.fuel inner type) then throw ⟨"51.3.2", "the type comes from another built-in type"⟩
    -- A character that the smaller type of strings does not have is in none of its values (X.680, C.5.4), nor is a string that is no time in a type of times.
    return .of (inner.kind.takes value && (← permitsAs spec fuel [] inner value count).inRoot)

/-- Whether a character is in one of the values that an alphabet's constraint lets through (X.680, 51.7.3, sentence 3): a string that it has
contains it, a type has it, or it is in a range. A size alone lets all of them through but for 0. -/
def inAlphabet (spec : Spec) (fuel : Nat) (scope : Scope) (parent : Form) (by_ : Constraint) (code : Nat) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let .mk constraint _ := by_
    match constraint with
    | .subtype root more =>
      let answer ← characterIn spec fuel scope parent root code
      match more with
      | none => return answer
      | some none => return answer.marked (.of false)
      | some (some more) => return answer.marked (← characterIn spec fuel scope parent more code)
    | _ => throw ⟨"51.7.3", "an alphabet has another constraint than a set of strings"⟩

def characterIn (spec : Spec) (fuel : Nat) (scope : Scope) (parent : Form) (own : Elements) (code : Nat) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let sub (own : Elements) := characterIn spec fuel scope parent own code
    match own with
    | .all => return .of true
    | .union a b => return (← sub a).union (← sub b)
    | .intersection a b => return (← sub a).intersection (← sub b)
    | .except .all b => return (Answer.of true).except (← sub b)
    | .except a b => return (← sub a).except (← sub b)
    | .one written => match valueOf spec spec.fuel scope parent written with
      | .ok (.string all) => return .of (all.contains code)
      | .ok _ => throw ⟨"51.7.3", "this is no string"⟩
      | .error why => match readType written with
        | some inner => characterOfType spec fuel scope inner code
        | none => throw why
    | .includes inner => characterOfType spec fuel scope inner code
    | .range low isLowOpen high isHighOpen =>
      let answer ← inRangeOf spec scope parent low isLowOpen high isHighOpen (.string [code])
      return answer
    | .size by_ =>
      -- Strings of some size have every character, if that size is not only 0.
      let zero ← permits spec fuel [] { kind := .integer [], tags := [], builtin := "IntegerType", constraints := [(scope, by_)] } (.integer 0)
      let one ← permits spec fuel [] { kind := .integer [], tags := [], builtin := "IntegerType", constraints := [(scope, by_)] } (.integer 1)
      return .of (one.inRoot || !zero.inRoot)
    | _ => throw ⟨"51.7.3", "an alphabet has only values, types, ranges and sizes"⟩

/-- Whether a string of one character can be a value of a type, with its own alphabet. -/
def characterOfType (spec : Spec) (fuel : Nat) (scope : Scope) (inner : Ty) (code : Nat) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let inner ← form spec spec.fuel scope inner
    match inner.kind with
    | .string name =>
      if !hasCharacter name code then return .of false
      let answers ← inner.constraints.mapM fun (place, .mk constraint _) => match constraint with
        | .subtype (.alphabet by_) _ => inAlphabet spec fuel place { inner with constraints := [] } by_ code
        | .subtype root _ => characterIn spec fuel place { inner with constraints := [] } root code
        | _ => pure (Answer.of true)
      return .of (answers.all (·.inRoot))
    | _ => throw ⟨"51.7.3", "this is no type of strings"⟩

/-- The characters that `\N{name}` stands for in a pattern: a string of one character, or all that a type of strings has (X.680, A.2.4). -/
def characterNamed (spec : Spec) (fuel : Nat) (scope : Scope) (name : String) : Option (Nat → Bool) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let token : Token := ⟨"", name, .name name⟩
    if isIdentifier name then
      match valueOf spec spec.fuel scope { kind := .string "UniversalString", tags := [], builtin := "" } [token] with
      | .ok (.string [code]) => some (· == code)
      | _ => none
    else
      let type : Ty := if Gen.stringTypes.any (·.1 == name) then .string name else .defined ⟨none, name⟩ none
      -- Whether a type can be read is the same for each character that it can have, and all types of strings have the space (X.680, 41).
      match characterOfType spec fuel scope type 32 with
      | .ok _ => some fun code => (characterOfType spec fuel scope type code).toOption.any (·.inRoot)
      | .error _ => none

/-- A range of numbers, characters, times, durations or recurrences (X.680, 51.4 and 51.11 to 51.13). Each end is a value of the parent (X.680, 50.7).
For durations, times and recurrences only those that are alike are in it. -/
def inRangeOf (spec : Spec) (scope : Scope) (parent : Form) (low : Option Written) (isLowOpen : Bool) (high : Option Written)
    (isHighOpen : Bool) (value : Val) : Result Answer := do
  match value with
  | .time own =>
    -- How often: ends are whole numbers, and without a limit it is more than any (X.680, 51.13.2 to 51.13.4).
    if let some times := own.recurrence? then
      let above ← match low with
        | none => pure true
        | some written => do
          let n ← intOf spec spec.fuel scope [] written
          -- The range is over how many digits the number of recurrences has (X.680, 51.13.4, sentence 3).
          pure (times.all fun (times : Nat) => let digits := digitCount times; if isLowOpen then n < digits else n ≤ digits)
      let below ← match high with
        | none => pure true
        | some written => do
          let n ← intOf spec spec.fuel scope [] written
          pure (times.any fun (times : Nat) => let digits := digitCount times; if isHighOpen then (digits : Int) < n else (digits : Int) ≤ n)
      return .of (above && below)
    let read (written : Option Written) : Result (Option Time) := match written with
      | none => pure none
      | some written => do
        let .time own ← valueOf spec spec.fuel scope parent written | throw ⟨"51.12.2", "the end is no time"⟩
        pure (some own.canonical)
    let low ← read low
    let high ← read high
    let isBefore (a b : Time) : Option Bool := match a, b with
      | .interval (.length a), .interval (.length b) => a.isBefore b
      | a, b => a.isBefore b
    -- Both ends are alike (X.680, 51.11.3, 51.12.3 and 51.12.4).
    if let some a := low then if let some b := high then
      if (isBefore a b).isNone then throw ⟨"51.12.3", "the ends have other settings"⟩
    -- A duration is compared by its one form (X.680, 38.2.3).
    let own := own.canonical
    let above := low.all fun end_ => (isBefore end_ own).getD false && !(isLowOpen && end_ == own)
    let below := high.all fun end_ => (isBefore own end_).getD false && !(isHighOpen && end_ == own)
    return .of (above && below)
  | _ =>
    let end_ (written : Option Written) (isOpen : Bool) : Result End := match written with
      | none => pure none
      | some written => do pure (some (← valueOf spec spec.fuel scope parent written, isOpen))
    let low ← end_ low isLowOpen
    let high ← end_ high isHighOpen
    -- In an alphabet both ends are one character each (X.680, 51.4.4, sentence 4).
    for one in low.toList ++ high.toList do
      if let .string all := one.1 then if all.length != 1 then throw ⟨"51.4.4", "an end has more than one character"⟩
    match inRange low high value with
    | some own => return .of own
    | none => throw ⟨"51.4.2", if value matches .real _ then "these numbers are too large here to compare" else "a range is not for this type"⟩

/-- WITH COMPONENTS (X.680, 51.8.5 to 51.8.10): each component that is named has a value that its constraint lets through where it is there, and is
there or not as asked. Without `...` the others are absent if they can be, and those that are named without a word have to be there
(X.680, 51.8.7 and 51.8.10.3). -/
def componentsAllowed (spec : Spec) (fuel : Nat) (scope : Scope) (type : Form) (isPartial : Bool)
    (all : List (String × Option Constraint × Option Demand)) (value : Val) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    -- For a duration it is about the sequence that stands for it (X.680, 38.4.4.1); for these three about the text's (X.680, 36.4, 37.4 and 44.4).
    let (type, value) ← match type.kind, value with
      -- For a number it is about its mantissa, base and exponent (X.680, 21.4).
      | .real, .real own => match realValue? own, realType with
        | some value, some inner => do pure (← form spec spec.fuel (.mk (ownModule .explicit) []) inner, value)
        | _, _ => return .of false
      | kind, .time (.interval (.length own)) =>
        if !kind.isTime then pure (type, value)
        else match durationType with
          | some inner => do pure (← form spec spec.fuel (.mk (ownModule .automatic) []) inner, durationValue own)
          | none => pure (type, value)
      | kind, value => match kind.associated? with
        | some (place, inner) => do pure (← form spec spec.fuel place inner, value)
        | none => pure (type, value)
    let (members, isChoice, isSequence) ← match type.kind with
      | .sequence own => pure (own, false, true)
      | .set own => pure (own, false, false)
      | .choice own => pure (own, true, false)
      | _ => throw ⟨"51.8.2", "WITH COMPONENTS is not for this type"⟩
    let names := all.map (·.1)
    let order := members.all.map (·.name)
    if !(twice names).isEmpty then throw ⟨"51.8.6", "a component is named twice"⟩
    if let some name := names.find? fun name => !order.contains name then throw ⟨"51.8.6", s!"`{name}` is no component"⟩
    if isSequence && names != order.filter names.contains then throw ⟨"51.8.6", "the components are not in their order"⟩
    if isChoice && 1 < (all.filter fun (_, _, demand) => demand matches some .present).length then
      throw ⟨"51.8.10.2", "two alternatives are PRESENT"⟩
    -- Only what is OPTIONAL can be made absent, and an alternative (X.680, 51.8.7, sentence 2, and 51.8.10.1).
    let canBeAbsent (one : Component) : Bool := isChoice || one.presence matches .optional
    let answers ← members.all.mapM fun one => do
      let own := value.component? one.name
      match all.lookup one.name with
      | none => return Answer.of (isPartial || own.isNone || !canBeAbsent one)
      | some (by_, demand) =>
        let isThere := match demand with
          | some .present => own.isSome
          | some .absent => own.isNone
          | some .optional => true
          | none => isPartial || isChoice || own.isSome || !canBeAbsent one
        match by_, own with
        | some by_, some own =>
          let inner ← componentForm spec spec.fuel one
          let answer ← permits spec fuel [] { inner with constraints := inner.constraints ++ [(scope, by_)] } own
          return ⟨isThere && answer.inRoot, isThere && answer.isIn, by_.isExtensible⟩
        | some by_, none => return ⟨isThere, isThere, by_.isExtensible⟩
        | none, _ => return Answer.of isThere
    return ⟨answers.all (·.inRoot), answers.all (·.isIn), answers.any (·.isExtensible)⟩

/-- Whether a value of an open type is a value of a type (X.680, 51.6.2; X.681, 14.2). One of another type of strings or of times can be none of it, though the two
types have values in common. -/
def inType (spec : Spec) (fuel : Nat) (scope : Scope) (type : Ty) (value : Val) : Result Bool := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let own ← form spec spec.fuel scope type
    match value with
    | .open_ place inner value =>
      let inner ← form spec spec.fuel place inner
      if ← haveMappings spec spec.fuel inner own then return own.kind.takes value && (← permits spec fuel [] own value).isIn else return false
    | value => return own.kind.takes value && (← permits spec fuel [] own value).isIn

/-- The rows of the table of a set that the components named behind `@` choose (X.682, 10.5, 10.6 and 10.12), with what they were chosen by: the class and
the column of the type, each component with its column, and the table. None when one of the components is not there (X.682, 10.18). -/
def chosenRows (spec : Spec) (fuel : Nat) (scope : Scope) (around : Around) (type : Form) (set : Written) (at_ : List (Option Nat × List String)) :
    Result (Option (Class × Objects × List String × List (List String × Val) × List Row × List Row)) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let some (_, _, path) := type.field? | throw ⟨"X.682, 10.1", "a table is not for this type"⟩
    let class_ ← type.classOf spec spec.fuel
    let objects ← objectsOf spec spec.fuel scope class_ set
    if objects.all.isEmpty then
      if objects.more.isNone then throw ⟨"X.681, 15.12", "the table is empty and stays so"⟩
      -- A set of values from objects needs one of them when it is used (X.681, 15.9, sentences 2 and 3).
      if !["ObjectClassFieldType", "InstanceOfType"].contains type.builtin then throw ⟨"X.681, 15.9", "the set of objects has none yet"⟩
    -- The components with the names of their columns. One that is not there chooses no row (X.682, 10.18).
    let referenced ← at_.mapM fun (level, names) => do
      let some (value, inner) := around.start? level |
        if around.getLast?.any (·.2.builtin == "outside") then return none else throw ⟨"X.682, 10.10", "there is no such level"⟩
      match ← valueAt spec spec.fuel value inner names with
      | none => return none
      | some (value, inner) =>
        let some (_, _, column) := inner.field? | throw ⟨"X.682, 10.15", "the component is no field of the class"⟩
        return some (column, value)
    if referenced.any (·.isNone) then return none
    let referenced := referenced.filterMap id
    -- A column whose type another one says needs that one, too (X.681, 9.8 and 9.10).
    let columns := (path :: referenced.map (·.1)).flatMap (withGovernor spec class_)
    let rows := (← objects.all.mapM (rowsOf spec spec.fuel columns.eraseDups)).flatten
    let selected ← rows.filterM fun row => referenced.allM fun (column, value) => cellHas spec fuel row column value
    return some (class_, objects, path, referenced, rows, selected)

/-- A table (X.682, 10): whether a value is in the column of its field, in one of the rows that the components named behind `@` choose (X.682, 10.5,
10.6, 10.19 and 10.20). A field whose type goes by the object needs one row, and has just one where an identifier chooses it (X.682, 10.21). The rows are those of the table of the set (X.682, 10.2 and 10.12). These values are the root. When the set can get more,
a value can also be one of an object that is not there yet, which has no unique field with a value that one of the set has (X.681, 12.8 and
12.9); the type can't get more by that (X.681, 12.7). -/
def inTable (spec : Spec) (fuel : Nat) (scope : Scope) (around : Around) (type : Form) (set : Written) (at_ : List (Option Nat × List String))
    (own : Val) : Result Answer := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    -- Where `@` leads to what a default is without, nothing is asked of it until the value of the sequence is there (X.682, 10.17 and 10.18).
    let isOutside := around.getLast?.any (·.2.builtin == "outside") && !at_.isEmpty
    let some (class_, objects, path, referenced, rows, selected) ← chosenRows spec fuel scope around type set at_ | return .of isOutside
    let isUnique (column : List String) : Bool := match fieldAt spec spec.fuel class_ column with
      | .ok (_, .value _ _ isUnique _) => isUnique
      | _ => false
    let isVariable := match fieldAt spec spec.fuel class_ path with
      | .ok (_, .type ..) | .ok (_, .variableValue ..) | .ok (_, .variableValueSet ..) => true
      | _ => false
    if isVariable && selected.length > 1 && referenced.any (isUnique ·.1) then return .of false
    if ← selected.anyM fun row => cellHas spec fuel row path own then return .of true
    if objects.more.isNone then return .of false
    let unique := ((path, own) :: referenced).filter (isUnique ·.1)
    let isKnown ← unique.anyM fun (column, value) => rows.anyM fun row => cellHas spec fuel row column value
    return ⟨false, !isKnown, false⟩

/-- Whether the cell of a row in a column has a value: it is a value of the type, that value, or one of the set (X.682, 10.6 and 10.19). -/
def cellHas (spec : Spec) (fuel : Nat) (row : Row) (path : List String) (own : Val) : Result Bool := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let bare := match own with
      | .open_ _ _ own => own
      | own => own
    match ← row.read spec path with
    | .empty => return false
    | .type place type => inType spec fuel place type own
    | .value one isVariable => return one.same (if isVariable then bare else own)
    | .set of isVariable =>
      let own := if isVariable then bare else own
      return of.kind.takes own && (← permits spec fuel [] of own).isIn
end

/-- The type that a value of any type has, as the table on it says by what is around it (X.682, 10.5 and 10.6): the type in its cell, or that in the field
which says the type of a value (X.681, 9.8). None where no table with `@` is, or no object that is known. -/
def typeInTable (spec : Spec) (fuel : Nat) (around : Around) (type : Form) : Result (Option (Scope × Ty)) := do
  let relation := type.constraints.findSome? fun (scope, .mk constraint _) => match constraint with
    | .relation set at_ => if at_.isEmpty then none else some (scope, set, at_)
    | _ => none
  let some (scope, set, at_) := relation | return none
  let some (class_, _, path, _, _, selected) ← chosenRows spec fuel scope around type set at_ | return none
  let column := ((withGovernor spec class_ path).getLast?).getD path
  return selected.findSome? fun row => match row.cell? column with
    | some (_, .type place type) => some (place, type)
    | _ => none

/-- How many items are the type of an exception identifier, before its colon (X.680, 53.2). -/
def exceptionType? (own : Written) : Option Nat :=
  (table.lengths "Type" own).find? fun n => (own[n]?).any (·.item == .sign ":")

/-- The value of an EXTERNAL with its data as octets, which its type in the text has (X.680, 37.5): who reads an encoding keeps whether they came as bits or as the encoding
of some type (X.690, 8.18.6 to 8.18.8). -/
def Val.withOctets : Val → Val
  | .components all => .components (all.map fun (name, value) => (name, if name != "data-value" then value else match value with
    | .encoded own => .octets own
    | .bits own => .octets (octetsOfBits own)
    | own => own))
  | own => own

/-- Whether a value belongs to a type, with all types inside of it: it is of its kind, each component, member and alternative belongs to its own one, and so all
constraints of all of them let it through (X.680, 49.1 and 51; X.682, 10). `around` is what it is in. -/
def belongs (spec : Spec) : (fuel : Nat) → Around → Form → Val → Result Bool
  | 0, _, _, _ => circle
  | fuel + 1, around, type, own => do
    if !type.kind.takes own then return false
    if !(← permits spec fuel around type own).isIn then return false
    -- What a name stands for is written elsewhere, so that no `@` in it leads out of it (X.682, 10.10 and 10.13).
    let inside := (own, type) :: if type.reference.isSome then [] else around
    match type.kind, own with
    | .sequence members, .components all | .set members, .components all => do
      -- One that was added and has another value than its default is given, with all that has to be there then (X.680, 25.13 and 25.15).
      let given ← all.filterM fun (name, value) => match members.all.find? (·.name == name) with
        | some one => match one.presence with
          | .default written => do return !(← valueOf spec fuel one.scope (← componentForm spec fuel one) written).same value
          | _ => return true
        | none => return false
      if !(checkComponents members false (given.map (·.1))).isOk then return false
      all.allM fun (name, value) => match members.all.find? (·.name == name) with
        | some one => do belongs spec fuel inside (← componentForm spec fuel one) value
        -- What a newer version has added is in a type that can get more (X.680, 6, sentence 4, and 7.1).
        | none => return name == "..." && members.more.isSome
    | .choice members, .choice name value => match members.all.find? (·.name == name) with
      | some one => do belongs spec fuel inside (← componentForm spec fuel one) value
      | none => return false
    | .sequenceOf _ place of, .list all | .setOf _ place of, .bag all =>
      let inner ← form spec fuel place of
      all.allM (belongs spec fuel inside inner)
    | .open_, .open_ place inner value => do belongs spec fuel [] (← form spec fuel place inner) value
    -- The values of these three are those of their sequences, with what those make absent (X.680, 36.5, 37.5 and 44.5).
    | .embeddedPdv, _ | .external, _ | .characterString, _ => match type.kind.associated? with
      | some (place, inner) => do belongs spec fuel inside (← form spec fuel place inner) (if type.kind matches .external then own.withOctets else own)
      | none => return false
    -- The type behind CONTAINING is written in the same one, so that `@` leads out of it.
    | .bitString _, .containing value | .octetString, .containing value => match type.contents? with
      | some (place, some inner, _) => do belongs spec fuel inside (← form spec fuel place inner) value
      | _ => return false
    | _, _ => return true

/-! ## What can't be tried value by value -/

/-- Whether a value is one of a type's root: it belongs to the type, and what the last constraint has added counts for nothing (X.680, 50.8 and 50.11). -/
def isInRoot (spec : Spec) (own : Form) (value : Val) : Result Bool := do
  return (← belongs spec spec.fuel [] own value) && (← permits spec spec.fuel [] own value).inRoot

/-- That a type has a value, which each set of values and each constrained type has to have (X.680, 16.7, 49.7 and C.6.2). -/
def HasValue (spec : Spec) (own : Form) : Prop :=
  ∃ value, isInRoot spec own value = .ok true

/-- That all values of a type are values of another one, too, those that were added as well: a type has to be so that is given for a set of values (X.680, C.6.4). -/
def AllMap (spec : Spec) (own other : Form) : Prop :=
  haveMappings spec spec.fuel own other = .ok true ∧ ∀ value, belongs spec spec.fuel [] own value = .ok true → belongs spec spec.fuel [] other value = .ok true

/-- What an exception identifier says: a value with its type, a whole number where no type stands there (X.680, 53.2, sentences 3 and 4, and 53.4). -/
def exceptionValue (spec : Spec) (scope : Scope) (own : Written) : Result Val := do
  match exceptionType? own with
  | some n =>
    let some type := readType (own.take n) | throw ⟨"53.4", "this is no type"⟩
    let type ← form spec spec.fuel scope type
    let value ← valueOf spec spec.fuel scope type (own.drop (n + 1))
    if ← belongs spec spec.fuel [Around.outside] type value then return value else throw ⟨"53.2", "an exception identifier is no value of its type"⟩
  | none => return .integer (← intOf spec spec.fuel scope [] own)

/-- spec 063 FR8: what belongs to a type is of its kind: no number is a truth value, whatever a constraint on it lets through. -/
theorem takes_of_belongs {spec : Spec} {fuel : Nat} {around : Around} {own : Form} {value : Val} (h : belongs spec fuel around own value = .ok true) :
    own.kind.takes value = true := by
  cases fuel with
  | zero => simp [belongs, circle] at h
  | succ fuel =>
    cases taken : own.kind.takes value with
    | true => rfl
    | false => simp [belongs, taken, pure, Except.pure] at h

/-! ## Contexts of OSI -/

/-- A presentation context of OSI: its number, and the transfer syntaxes that it has or that are proposed for it. -/
structure PresentationContext where
  number : Int
  syntaxes : List (List Nat)
deriving Repr, Inhabited

/-- Where values are exchanged that say in which syntax something in them is: in OSI with the contexts that are defined, and with those that are proposed
while contexts are negotiated, or elsewhere (X.680, 3.8.56). -/
inductive Environment where
  | osi (defined : List PresentationContext) (proposed : Option (List PresentationContext))
  | other
deriving Repr, Inhabited

/-- Whether an `identification` can be used there, in EMBEDDED PDV, EXTERNAL and CHARACTER STRING alike (X.680, 36.6, 36.7, 37.6 and 44.6). A context by its
number is one that is defined, in OSI alone and not while contexts are negotiated. While they are, it is one that is proposed, with a transfer syntax that is
proposed for it. -/
def allowsIdentification : Environment → (identification : Val) → Bool
  | .osi defined none, .choice "presentation-context-id" (.integer n) => defined.any (·.number == n)
  | .osi _ (some proposed), .choice "context-negotiation" own =>
    match own.component? "presentation-context-id", own.component? "transfer-syntax" with
    | some (.integer n), some (.arcs arcs) => proposed.any fun one => one.number == n && one.syntaxes.contains arcs
    | _, _ => false
  | _, .choice "presentation-context-id" _ | _, .choice "context-negotiation" _ => false
  | _, _ => true

/-! ## Types with additions -/

/-- Whether a type can get more: it has an extension marker, or the last constraint on it has one (X.680, 3.8.41, 50.8 and 50.11). -/
def Form.isExtensible (own : Form) : Bool :=
  (match own.kind with
    | .sequence all | .set all | .choice all => all.more.isSome
    | .enumerated _ more => more.isSome
    | _ => false) || (own.constraints.getLast?).any fun (_, by_) => by_.isExtensible

/-- Whether another type is this one with more additions at the place for them, or with none (X.680, 3.8.31, 3.8.39 and 3.8.40): the same extension root, and
the same additions as far as this one has some. Two types are extension-related when one of them is so to the other (X.680, 3.8.38). -/
def isExtendedBy (spec : Spec) (own other : Form) : Result Bool := do
  let begins (a b : List (List String)) : Bool := b.take a.length == a
  let items (one : Component) : Result (List String) := do
    let type ← componentForm spec spec.fuel one
    let presence ← match one.presence with
      | .required => pure []
      | .optional => pure ["OPTIONAL"]
      | .default written => do pure ("DEFAULT" :: (← normalValue spec spec.fuel one.scope type written))
    return one.name :: type.tags.map (fun tag => toString (repr tag)) ++ (← normal spec spec.fuel [] one.scope one.type).items ++ presence
  let addition : Addition → Result (List String)
    | .one own => items own
    | .group version all => do return "[[" :: toString (repr version) :: (← all.mapM items).flatten
  let members (a b : Members) : Result Bool := do
    if a.more.isSome != b.more.isSome then return false
    return (← a.first.mapM items) == (← b.first.mapM items) && (← a.last.mapM items) == (← b.last.mapM items) &&
      begins (← (a.more.getD []).mapM addition) (← (b.more.getD []).mapM addition)
  let isSame ← match own.kind, other.kind with
    | .sequence a, .sequence b | .set a, .set b | .choice a, .choice b => members a b
    | .enumerated root more, .enumerated root' more' =>
      pure (root == root' && more.isSome == more'.isSome && (more'.getD []).take (more.getD []).length == more.getD [])
    | _, _ => do
      pure ((← normal spec spec.fuel [] own.base.1 own.base.2).items == (← normal spec spec.fuel [] other.base.1 other.base.2).items)
  -- In a constraint the additions stand behind all else (X.680, 50.1).
  let by_ (type : Form) : Result (List (List String)) := type.constraints.mapM fun (scope, one) => normalConstraint spec spec.fuel scope type one
  let (ours, theirs) := (← by_ own, ← by_ other)
  let last := ((ours.getLast?).getD [], (theirs.getLast?).getD [])
  -- The round bracket at the end is no part of what goes on.
  let isLonger := last.1 == last.2 || own.isExtensible && last.2.take (last.1.length - 1) == last.1.dropLast
  return own.tags == other.tags && isSame && ours.dropLast == theirs.dropLast && isLonger

/-! ## Abstract syntaxes -/

/-- An abstract syntax: an object of the class ABSTRACT-SYNTAX, with its parameters left open (X.681, B.2 and B.5; X.683, 10.1 and 10.2). They can only be used in constraints: anywhere
else nothing can be read for one (X.683, 10.2). -/
def abstractSyntax (spec : Spec) (module name : String) : Result Object := do
  let some module := spec.modules.find? (·.name == module) | throw ⟨"13.10", s!"`{module}` is no module that is here"⟩
  let some (place, found) := spec.assigned? spec.fuel module name | throw ⟨"14.4", s!"`{name}` is no name here"⟩
  let some inside := bind? default place found (found.parameters.map fun all => all.map fun _ => openParameter) |
    throw ⟨"X.683, 9.6", s!"`{name}` has other parameters"⟩
  let .object link written := found.meaning | throw ⟨"X.681, B.2", s!"`{name}` is no abstract syntax"⟩
  objectOf spec spec.fuel inside (← classNamed spec spec.fuel inside link none) "" written

/-- The one type whose values are those of an abstract syntax (X.681, B.2, sentence 3). -/
def abstractSyntaxType (spec : Spec) (own : Object) : Result Form :=
  match own.setting? "Type" with
  | some (.type place type) => form spec spec.fuel place type
  | _ => throw ⟨"X.681, B.2", "the abstract syntax says no type"⟩

/-- Whether an abstract syntax says that whoever decodes takes invalid encodings, too, and decides what to do with them (X.681, B.2, sentence 4). -/
def handlesInvalidEncodings (spec : Spec) (own : Object) : Result Bool :=
  match own.setting? "property", own.of.field? "property" with
  | some (.written scope written), some (.value _ type _ _) => do
    match ← valueOf spec spec.fuel scope (← form spec spec.fuel own.of.scope type) written with
    | .bits bits => return bits.head?.getD false
    | _ => throw ⟨"X.681, B.2", "the property is no string of bits"⟩
  | _, _ => throw ⟨"X.681, B.2", "this is no abstract syntax"⟩

end Crypto.Asn1
