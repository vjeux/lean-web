import Crypto.Asn1.Constraints
import Crypto.Ber.Contents

/-!
# What makes modules illegal

The rules of X.680 to X.683 that a specification has to keep to and that are not about how it is written, nor needed to say what it means:
tags that have to be distinct, what may be in itself, what a parameter may be, what a class may ask for. `Spec.wrong` gives all that is
wrong with modules, each with the place in the texts that says so.

A comment names a sentence of the texts by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-! ## Distinct tags -/

/-- What a component can begin with, for tags that have to be distinct: a tag, any tag at all (an open type, whose tag nobody knows, X.681, 14.2 b), or what may
be added some day where a type can get more, which has another tag than all types (X.680, 52.7.1 and 52.7.3). -/
inductive Start where
  | tag (own : Tag)
  | any
  | added
deriving Repr, DecidableEq, Inhabited

/-- All tags that values of a type can have, with one for what can still be added: the outermost tag, or those of all alternatives of a choice
without one (X.680, 29.8, 29.9 and 52.7.1). -/
def startsOf (spec : Spec) : (fuel : Nat) → Form → Result (List Start)
  | 0, _ => circle
  | fuel + 1, own => match own.tags with
    | tag :: _ => .ok [.tag tag]
    | [] => match own.kind with
      | .choice members => do
        let all ← members.all.mapM fun one => do startsOf spec fuel (← componentForm spec fuel one)
        return all.flatten ++ if members.more.isSome then [.added] else []
      | _ => .ok [.any]

/-- Whether two of these can't be told apart: the same tag twice, an open type with whatever stands beside it (X.681, 14.2 b), and two places where something can be
added (X.680, 52.7.3). -/
def meet (a b : List Start) : Bool :=
  (a.contains .any && !b.isEmpty) || (b.contains .any && !a.isEmpty) || a.any b.contains

/-- A component for these rules: its name, whether it can be left out, and what it can begin with. -/
abbrev Told := String × Bool × List Start

/-- Up to and with the first one that can't be left out. -/
def upToNeeded (all : List Told) : List Told :=
  all.takeWhile (·.2.1) ++ (all.dropWhile (·.2.1)).take 1

/-- The components of a sequence that have to be told apart, one after the other (X.680, 25.6 and 25.6.1): each that can be left out with those behind
it, up to and with the first one that can't. -/
def sequenceTags : List Told → List Fault
  | [] => []
  | (name, canBeLeftOut, own) :: more =>
    (if canBeLeftOut then
      ((upToNeeded more).filter fun (_, _, other) => meet own other).map fun (other, _, _) =>
        ⟨"25.6.1", s!"`{name}` and `{other}` can begin with the same tag"⟩
      else []) ++ sequenceTags more

/-- What is wrong with the tags of a type's components, once they have those of automatic tagging: in a sequence as above; in a set and in a choice all are distinct (X.680, 27.3, sentence 1, and 29.3),
and those that were added go up in the canonical order (X.680, 27.3, sentence 2, and 29.7). -/
def wrongTags (spec : Spec) (fuel : Nat) (own : Kind) : Result (List Fault) := do
  let start (one : Component) : Result Told := do
    return (one.name, !(one.presence matches .required), ← startsOf spec fuel (← componentForm spec fuel one))
  let marker (own : Members) : List Told :=
    if own.more.isSome then [("...", true, [.added])] else []
  let distinct (rule : String) : List Told → List Fault
    | all => all.zipIdx.flatMap fun ((name, _, a), i) => ((all.drop (i + 1)).filter fun (_, _, b) => meet a b).map fun (other, _, _) =>
        ⟨rule, s!"`{name}` and `{other}` have the same tag"⟩
  let goUp (rule : String) (own : Members) : Result (List Fault) := do
    let tags ← own.added.mapM fun one => do return (one.name, (← componentForm spec fuel one).tags.head?)
    return (tags.zip (tags.drop 1)).filterMap fun
      | ((name, some a), (other, some b)) => if a.isBefore b then none else some ⟨rule, s!"the tag of `{other}` is not behind that of `{name}`"⟩
      | _ => none
  match own with
  | .sequence own =>
    let first ← own.first.mapM start
    -- What can be added stands at its place (X.680, 52.7.1 b and c), and can be left out.
    let added := (← own.added.mapM start) ++ marker own
    let last ← own.last.mapM start
    -- With components behind the second marker each addition is another one than all behind it up to there (X.680, 25.7).
    let behind := if last.isEmpty then [] else added.zipIdx.flatMap fun ((name, _, a), i) =>
      ((added.drop (i + 1) ++ upToNeeded last).filter fun (_, _, b) => meet a b).map fun (other, _, _) =>
        (⟨"25.7", s!"the addition `{name}` and `{other}` can begin with the same tag"⟩ : Fault)
    -- The root by itself (X.680, 25.6.2), and all in their order (X.680, 25.6.3).
    return (sequenceTags (first ++ last) ++ sequenceTags (first ++ added ++ last) ++ behind).eraseDups
  | .set own => return distinct "27.3" ((← own.all.mapM start) ++ marker own) ++ (← goUp "27.3" own)
  | .choice own => return distinct "29.3" ((← own.all.mapM start) ++ marker own) ++ (← goUp "29.7" own)
  | _ => return []

/-! ## Types -/

/-- The types inside of one as it is written. -/
def Ty.inner : Ty → List Ty
  | .sequence (.mk first more last _) | .set (.mk first more last _) | .choice (.mk first more last _) =>
    let all := first ++ more.getD [] ++ last.getD []
    (partsOf all).map (·.2.1) ++ all.flatMap fun
      | .componentsOf type => [type]
      | .group _ parts => parts.filterMap fun | .componentsOf type => some type | _ => none
      | _ => []
  | .sequenceOf _ of | .setOf _ of | .selection _ of | .tagged _ _ _ _ of | .instructed _ _ of | .constrained of _ => [of]
  | _ => []

/-- The version numbers of the groups in a type, none for an addition without one, in the order in which they stand (X.680, 25.16). -/
def Ty.versions : Ty → List (List (Option Nat))
  | .sequence (.mk _ (some more) _ _) | .set (.mk _ (some more) _ _) | .choice (.mk _ (some more) _ _) =>
    [more.map fun
      | .group version _ => version
      | _ => none]
  | _ => []

/-- All types as they are written in one, itself first. `fuel` is how deep they can stand. -/
def Ty.allInside : (fuel : Nat) → Ty → List Ty
  | 0, own => [own]
  | fuel + 1, own => own :: own.inner.flatMap (allInside fuel)

/-- What is wrong with the version numbers of a module: when one addition has one, all are groups with one (X.680, 25.16, sentence 1, and 29.6), and
in each type they begin at 2 and go up (X.680, 25.16, sentence 2). -/
def wrongVersions (own : Module) : List Fault :=
  let all := (own.assignments.flatMap fun one => match one.meaning with
    | .type own => Ty.allInside one.written.length own
    | _ => []).flatMap Ty.versions
  let isUsed := all.any fun one => one.any (·.isSome)
  if !isUsed then []
  else (if all.any fun one => one.any (·.isNone) then [⟨"25.16", "an addition has no version number and others have one"⟩] else []) ++
    all.filterMap fun one =>
      let numbers := one.filterMap id
      if numbers.all (2 ≤ ·) && (numbers.zip (numbers.drop 1)).all fun (a, b) => a < b then none
      else some ⟨"25.16", s!"the version numbers {numbers} do not go up from 2"⟩

/-- Whether every character of a string is one that values of the parent type can have, for the strings in an alphabet (X.680, 50.10 and 51.7.3). -/
def hasCharacters (spec : Spec) (parent : Form) (codes : List Nat) : Bool :=
  codes.all fun code => parent.constraints.all fun (scope, .mk constraint _) => match constraint with
    | .subtype (.alphabet by_) _ => match inAlphabet spec spec.fuel scope { parent with constraints := [] } by_ code with
      | .ok answer => answer.inRoot
      | .error _ => true
    | _ => true

/-- The set of objects of a table that a constraint is, without its braces, if it is one. -/
def Constraint.table? : Constraint → Option Written
  | .mk (.relation objects _) _ => some (inside objects)
  | .mk (.subtype (.one objects) _) _ => if objects.head?.any (·.item == .sign "{") then some (inside objects) else none
  | _ => none

/-- Whether a set is about sizes alone, also by the types in it, so that how long a value of this kind is says whether it is in it. -/
def onlySizes (spec : Spec) (kind : Kind) : (fuel : Nat) → Scope → Elements → Bool
  | 0, _, _ => false
  | fuel + 1, scope, own =>
    let ofType (inner : Ty) : Bool := match form spec spec.fuel scope inner with
      | .ok it => it.constraints.all (fun (place, .mk constraint _) => match constraint with
          | .subtype root _ => onlySizes spec kind fuel place root
          | _ => false) && match it.kind, kind with
        -- Another type of strings has other characters.
        | .string a, .string b => a == b
        | .useful _, _ => false
        | _, _ => true
      | .error _ => false
    match own with
    | .size _ | .all => true
    | .includes inner => ofType inner
    | .one written => (readType written).any ofType
    | .union a b | .intersection a b | .except a b => onlySizes spec kind fuel scope a && onlySizes spec kind fuel scope b
    | _ => false

/-- Whether bits as they are written are as many as each constraint on the type that is about sizes alone lets through (X.680, 51.5.4). -/
def sizeFaults (spec : Spec) (type : Form) (bits : List Bool) : List Fault :=
  type.constraints.flatMap fun (scope, by_) => match by_ with
    | .mk (.subtype root _) _ =>
      if !onlySizes spec type.kind spec.fuel scope root then []
      else match permits spec spec.fuel [] { type with kind := .bitString [], constraints := [(scope, by_)] } (.bits bits) with
        | .ok answer => if answer.isIn then [] else [⟨"51.5.4", "the digits are more or fewer bits than the size allows"⟩]
        | .error why => [why]
    | _ => []

/-- What is wrong with the bits that value notation writes as digits for a type with names for bits: they are those bits and no more, so that a constraint on
their size is about how many digits there are (X.680, 22.16 and 51.5.4, with the examples of G.2.5.3 and G.2.5.4). Names give the bits with zeros behind them as
the type needs (X.680, 22.15). The notation is followed into what it is made of. -/
def wrongDigits (spec : Spec) : (fuel : Nat) → Scope → Form → Written → List Fault
  | 0, _, _, _ => []
  | fuel + 1, scope, type, own =>
    match type.kind, own with
    | .bitString (_ :: _), [token] => match token.item with
      | .bits text => sizeFaults spec type (bitsOfBinary text)
      -- Half octets with names lose the zeros at their end (X.680, 22.18, sentence 7).
      | .hex text => sizeFaults spec type (withoutZeros (bitsOfHex text))
      | _ => []
    | .sequence members, _ | .set members, _ =>
      if !own.head?.any (·.item == .sign "{") then [] else
      (commas (inside own)).flatMap fun one => match namedValue? one with
        | some (name, written) => match members.all.find? (·.name == name) with
          | some component => match componentForm spec spec.fuel component with
            | .ok inner => wrongDigits spec fuel scope inner written
            | .error _ => []
          | none => []
        | none => []
    | .choice members, first :: colon :: more =>
      if colon.item != .sign ":" then [] else match members.all.find? (·.name == first.text) with
        | some component => match componentForm spec spec.fuel component with
          | .ok inner => wrongDigits spec fuel scope inner more
          | .error _ => []
        | none => []
    | .sequenceOf name place of, _ | .setOf name place of, _ =>
      if !own.head?.any (·.item == .sign "{") then [] else match form spec spec.fuel place of with
        | .ok inner => (commas (inside own)).flatMap fun one => match name, namedValue? one with
          | some _, some (_, written) => wrongDigits spec fuel scope inner written
          | _, _ => wrongDigits spec fuel scope inner one
        | .error _ => []
    | _, _ => []

/-- The same for value notation in XML (X.680, 22.12). -/
def wrongXmlDigits (spec : Spec) : (fuel : Nat) → Form → List Node → List Fault
  | 0, _, _ => []
  | fuel + 1, type, own =>
    let solid := own.filter (!·.isBlank)
    let elements := solid.filter fun one => one matches .element ..
    match type.kind with
    | .bitString (_ :: _) =>
      let text := withoutWhite (String.join (own.map fun | .text own => own | _ => ""))
      if elements.isEmpty && !text.isEmpty && text.toList.all fun c => c == '0' || c == '1' || isWhite c then sizeFaults spec type (bitsOfBinary text)
      else []
    | .sequence members | .set members | .choice members => elements.flatMap fun one => match members.all.find? (·.name == one.name) with
      | some component => match componentForm spec spec.fuel component with
        | .ok inner => wrongXmlDigits spec fuel inner one.inside
        | .error _ => []
      | none => []
    | .sequenceOf _ place of | .setOf _ place of => match form spec spec.fuel place of with
      | .ok inner => elements.flatMap fun one => wrongXmlDigits spec fuel inner one.inside
      | .error _ => []
    | _ => []

mutual
/-- Whether a constraint of X.682 is in here: a table, contents, or one that only a comment says (X.680, 51.8.3). -/
def Constraint.hasGeneral : (fuel : Nat) → Constraint → Bool
  | 0, _ => false
  | fuel + 1, .mk constraint _ => match constraint with
    | .subtype root more => root.hasGeneral fuel || match more with
      | some (some more) => more.hasGeneral fuel
      | _ => false
    | _ => true

def Elements.hasGeneral : (fuel : Nat) → Elements → Bool
  | 0, _ => false
  | fuel + 1, own => match own with
    | .component by_ => by_.hasGeneral fuel
    | .components _ all => all.any fun (_, by_, _) => match by_ with
      | some by_ => by_.hasGeneral fuel
      | none => false
    | .union a b | .intersection a b | .except a b => a.hasGeneral fuel || b.hasGeneral fuel
    | _ => false
end

/-- What is wrong with the set of objects of a table: it is one of the class of the field (X.682, 10.4 and 10.15, sentence 2), and has an object or can get one
(X.681, 15.12, sentence 2). -/
def wrongTable (spec : Spec) (scope : Scope) (parent : Form) (objects : Written) (rule : String) : List Fault :=
  if isOpen spec.fuel scope objects then [] else
  match (do objectsOf spec spec.fuel scope (← parent.classOf spec spec.fuel) objects) with
  | .ok all => if all.all.isEmpty && all.more.isNone then [⟨"X.681, 15.12", "the table is empty and stays so"⟩] else []
  | .error why => if why.isMissing || why.rule != "X.681, 8.2" then [why] else [⟨rule, why.what⟩]

/-- Values of a type with which each answer comes that its constraints can give, for the types where a few are enough: all of a small type, and the whole numbers at which an
answer changes. -/
def Form.samples? (own : Form) (spec : Spec) : Option (List Val) := match own.kind with
  | .boolean => some [.boolean true, .boolean false]
  | .null => some [.null]
  | .enumerated root more => some ((root ++ more.getD []).map fun (name, _) => .enumerated name)
  | .integer _ => (numbersWritten spec spec.fuel own).map fun numbers => (0 :: numbers).eraseDups.map .integer
  | _ => none

/-- The value of a kind that has no element, for the kinds whose values have a size (X.680, 51.5.4). -/
def Kind.empty? : Kind → Option Val
  | .string _ => some (.string [])
  | .bitString _ => some (.bits [])
  | .octetString => some (.octets .empty)
  | .sequenceOf .. => some (.list [])
  | .setOf .. => some (.bag [])
  | .characterString => some (.components [])
  | _ => none

/-- Where the answer of a type's constraints can change: at a value, or at a size where they are about sizes alone. -/
inductive Sample where
  | value (own : Val)
  | size (n : Nat)

/-- What the constraints of a type say there. About a size they say of every value that is so long what they say of the empty one if it counts as so many. -/
def Form.answerAt? (own : Form) (spec : Spec) : Sample → Option Answer
  | .value one => (permits spec spec.fuel [] own one).toOption
  | .size n => own.kind.empty?.bind fun one => (permitsAs spec spec.fuel [] own one (some n)).toOption

/-- Samples at which each answer comes that a type's constraints can give; none where nobody can say so. -/
def Form.places? (own : Form) (spec : Spec) : Option (List Sample) :=
  if own.kind.empty?.isSome then
    let isAboutSizes := own.constraints.all fun (scope, .mk constraint _) => match constraint with
      | .subtype root more => (root :: (more.bind id).toList).all (onlySizes spec own.kind spec.fuel scope)
      | .user _ | .contents .. => true
      | .relation .. => false
    if isAboutSizes then (sizesWritten spec spec.fuel own).map fun sizes => (0 :: sizes).eraseDups.map Sample.size else none
  else (own.samples? spec).map (·.map Sample.value)

/-- Whether a constraint on a type is a set of values, and no table (X.681, 14.3, sentences 2 and 3). -/
def Form.isSet (own : Form) (spec : Spec) : Scope × Constraint → Bool
  | (scope, .mk (.subtype (.one written) _) _) => !own.isTable spec spec.fuel scope written
  | (_, .mk constraint _) => constraint matches .subtype ..

/-- Whether nobody can say what a constraint lets through, itself or by a type in it: a set of objects that can get more can get a value that fits (X.681, 12.3, sentence 6), and
what `@` chooses depends on another value. -/
def isUnsettled (spec : Spec) : (fuel : Nat) → Form → Scope × Constraint → Bool
  | 0, _, _ => true
  | fuel + 1, type, (scope, .mk constraint _) =>
    let canGetMore (set : Written) : Bool := match (do objectsOf spec spec.fuel scope (← type.classOf spec spec.fuel) set) with
      | .ok all => all.more.isSome
      | .error _ => true
    match constraint with
    | .relation set at_ => !at_.isEmpty || canGetMore set
    | .subtype root more =>
      let isTable := match root with
        | .one written => type.isTable spec spec.fuel scope written
        | _ => false
      match root, isTable with
      | .one written, true => canGetMore written
      | _, _ => (inElements spec fuel scope root) || more.any fun more => more.any (inElements spec fuel scope)
    | _ => false
where
  inElements (spec : Spec) : (fuel : Nat) → Scope → Elements → Bool
    | 0, _, _ => true
    | fuel + 1, scope, own =>
      let ofType (inner : Ty) : Bool := match form spec spec.fuel scope inner with
        | .ok it => it.constraints.any (isUnsettled spec fuel it)
        | .error _ => true
      match own with
      | .includes inner => ofType inner
      | .one written => (readType written).any ofType
      | .size by_ => isUnsettled spec fuel { kind := .integer [], tags := [universal 2], builtin := "IntegerType" } (scope, by_)
      | .union a b | .intersection a b | .except a b => inElements spec fuel scope a || inElements spec fuel scope b
      | _ => false

/-- A type without those constraints. It has all values of the type and perhaps more. -/
def Form.settled (own : Form) (spec : Spec) : Form :=
  { own with constraints := own.constraints.filter (!isUnsettled spec spec.fuel own ·) }

/-- Whether the set that a type is constrained to has no value, with what is behind its extension marker (X.680, 49.7, sentence 4, 16.7, sentence 3, and 50.1, note 6), where that
can be tried. A table behind it is no set of values, and may leave none. `false` says nothing: there is a value, or nobody can say that there is none. -/
def isEmptyType (spec : Spec) (own : Form) : Bool :=
  let own := { own with constraints := (own.constraints.reverse.dropWhile (!own.isSet spec ·)).reverse }.settled spec
  !own.constraints.isEmpty && (own.places? spec).any (·.all fun place => (own.answerAt? spec place).any (!·.isIn))

/-! ## Room for contents -/

/-- How many octets a character of a type of strings has at least (X.690, 8.23.7 to 8.23.9). -/
def octetsOfCharacter : String → Nat
  | "BMPString" => 2
  | "UniversalString" => 4
  | _ => 1

/-- No encoding of a value of a type by BER, CER or DER has fewer octets than this: two for each tag and the length behind it, and what the shortest of its values has (X.690, 8.1 to
8.14). Where nobody can say which values its constraints let through, all count. -/
def leastOctets (spec : Spec) : (fuel : Nat) → Form → Nat
  | 0, _ => 0
  | fuel + 1, own =>
    let least (all : List Nat) (otherwise : Nat) : Nat := match all with
      | [] => otherwise
      | first :: more => more.foldl min first
    let among (octets : Sample → Nat) (otherwise : Nat) : Nat := match own.places? spec with
      | some all => least ((all.filter fun one => (own.answerAt? spec one).any fun answer => answer.isIn || answer.isExtensible).map octets) otherwise
      | none => otherwise
    let ofSizes (octets : Nat → Nat) : Nat := among (fun | .size n => octets n | .value _ => 0) (octets 0)
    let ofComponent (one : Component) : Nat := match componentForm spec spec.fuel one with
      | .ok inner => leastOctets spec fuel inner
      | .error _ => 0
    2 * own.tags.length + match own.kind with
      | .boolean | .objectIdentifier | .relativeOid => 1
      | .integer _ => among (fun | .value (.integer n) => (Ber.writeInteger n).length | _ => 1) 1
      | .enumerated root more =>
        among (fun | .value (.enumerated name) => (((root ++ more.getD []).lookup name).map fun n => (Ber.writeInteger n).length).getD 1 | _ => 1) 1
      -- With names for its bits, zeros at the end can be left out (X.690, 8.6.2.4 and 11.2.2).
      | .bitString (_ :: _) => 1
      | .bitString [] => ofSizes fun n => 1 + (n + 7) / 8
      | .octetString => ofSizes id
      | .string name => ofSizes (octetsOfCharacter name * ·)
      | .sequenceOf _ place of | .setOf _ place of => match form spec spec.fuel place of with
        | .ok inner => ofSizes (leastOctets spec fuel inner * ·)
        | .error _ => 0
      | .sequence members | .set members => ((members.root.filter (·.presence matches .required)).map ofComponent).sum
      | .choice members => least (members.all.map ofComponent) 0
      | .open_ => 2
      | _ => 0

/-- Whether no value of the type behind CONTAINING has an encoding with room in the bits or octets that contain it, by BER, CER or DER (X.682, 11.4, sentence 5, and 11.6, sentence 5).
`false` says nothing: there is one, or nobody can say that there is none. -/
def hasNoRoom (spec : Spec) (parent inner : Form) : Bool :=
  let unit := if parent.kind matches .bitString _ then 8 else 1
  let least := unit * leastOctets spec spec.fuel inner
  -- What is let through is what stands between two samples, and an encoding is whole octets: so there is a size with room if this one has it, or the first whole one behind a sample.
  (parent.places? spec).any fun places =>
    (least :: places.filterMap fun | .size n => if least ≤ n then some ((n + unit - 1) / unit * unit) else none | .value _ => none).all fun n =>
      (parent.answerAt? spec (.size n)).any fun answer => !(answer.isIn || answer.isExtensible)

mutual
/-- What is wrong with the elements of a set for a type (X.680, 50 and 51): each has to be one that the type allows (X.680, 51.1), each value in it has
to be in the root of the parent (X.680, 50.7, 50.8, 50.10, 50.11 and 51.4.2, sentence 3), a type comes from the same built-in type (X.680, 51.3.2), and
what is inside is right, too. `parent` has the constraints that come before. -/
def wrongElements (spec : Spec) (fuel : Nat) (scope : Scope) (parent : Form) (isInAlphabet : Bool) (own : Elements) : List Fault :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    -- What says of the type's values that it is only base 2 is kept (X.680, 21.8, sentence 3).
    let bare := { parent with constraints := if parent.isBinaryOnly spec then parent.constraints else [] }
    -- In an alphabet there are only values, types, ranges and sizes (X.680, 51.7.3, sentence 2).
    let isStranger := isInAlphabet && !(own matches .one _ | .includes _ | .range .. | .size _ | .all | .union .. | .intersection .. | .except ..)
    if isStranger then [⟨"51.7.3", "an alphabet has only values, types, ranges and sizes"⟩] else
    let allows (element : Element) : List Fault := if parent.allows element isInAlphabet then [] else
      [⟨"51.1", s!"this element is not for the type {parent.kind.line}"⟩]
    let value (written : Written) : List Fault := match valueOf spec spec.fuel scope bare written with
      | .error why => [why]
      | .ok (.string codes) => if isInAlphabet then
            if hasCharacters spec parent codes then [] else [⟨"50.10", s!"`{(write written).trimAscii}` has characters that the parent type has not"⟩]
          else isIn written (.string codes)
      | .ok value => isIn written value
    let type (inner : Ty) : List Fault := match form spec spec.fuel scope inner with
      | .error why => [why]
      | .ok it => match haveMappings spec spec.fuel it parent with
        -- A type in a set has a value of the parent's root (X.680, C.6.2, sentence 2).
        | .ok true => if isEmptyType spec { parent with constraints := parent.constraints ++ [(scope, .mk (.subtype (.includes inner) none) none)] } then
            [⟨"C.6.2", "no value of the type is one of the parent"⟩] else []
        | .ok false => [⟨"51.3.2", "the type comes from another built-in type"⟩]
        | .error why => [why]
    match own with
    | .all => []
    | .union a b | .except a b =>
      wrongElements spec fuel scope parent isInAlphabet a ++ wrongElements spec fuel scope parent isInAlphabet b
    -- Settings on one side of an intersection say what the values on the other side are (X.680, 51.1, note to Table 12).
    | .intersection a b =>
      let withSettings (side : Elements) : Form := match side with
        | .settings _ => { parent with constraints := parent.constraints ++ [(scope, .mk (.subtype side none) none)] }
        | _ => parent
      wrongElements spec fuel scope (withSettings b) isInAlphabet a ++ wrongElements spec fuel scope (withSettings a) isInAlphabet b
    | .one written =>
      if parent.isTable spec spec.fuel scope written then wrongTable spec scope parent written "X.682, 10.4"
      else if parent.kind matches .open_ then match readType written with
        | some inner => (match form spec spec.fuel scope inner with | .ok _ => [] | .error why => [why])
        | none => [⟨"51.6.1", "this is no type"⟩]
      else match readType written, valueOf spec spec.fuel scope bare written with
        | some inner, .error _ => allows .contained ++ type inner
        | _, _ => allows .value ++ value written
    | .includes inner => allows .contained ++ type inner
    | .range low _ high _ =>
      if parent.kind.isTime then wrongTimeRange low high
      -- The ends of a range are values of the parent (X.680, 50.7, sentence 3, and 50.8, sentence 3).
      else allows .range ++ ((low.toList ++ high.toList).flatMap value).map (fun why => if why.rule == "50.10" then { why with rule := "50.7" } else why) ++
        if isInAlphabet then (low.toList ++ high.toList).flatMap oneCharacter else []
    | .size by_ => allows .size ++
        if by_.isPlain then wrongConstraint spec fuel scope { kind := .integer [], tags := [universal 2], builtin := "IntegerType", constraints := [notNegative] } by_
        else [⟨"51.5.3", "a size has another constraint than a set of numbers"⟩]
    | .alphabet by_ => allows .alphabet ++
        if !by_.isPlain then [⟨"51.7.3", "an alphabet has another constraint than a set of strings"⟩]
        else match by_ with
          | .mk (.subtype root more) _ => wrongElements spec fuel scope parent true root ++ match more with
            | some (some more) => wrongElements spec fuel scope parent true more
            | _ => []
          | _ => []
    | .component by_ => allows .inner ++ match parent.kind with
        | .sequenceOf _ place of | .setOf _ place of => match form spec spec.fuel place of with
          | .ok inner => wrongConstraint spec fuel scope inner by_
          | .error why => [why]
        | _ => [⟨"51.8.4", "WITH COMPONENT is not for this type"⟩]
    | .components isPartial all => allows .inner ++ (if parent.kind.isTime then (if isDurations then [] else [⟨"51.1", "inner subtyping on TIME is for durations alone"⟩]) ++ wrongDuration isPartial all else []) ++ match members? parent with
        | none => [⟨"51.8.2", "WITH COMPONENTS is not for this type"⟩]
        | some (members, isChoice) =>
          let names := all.map (·.1)
          -- Each component once, those of a sequence in its order, and one alternative PRESENT at most (X.680, 51.8.6, sentences 2 and 4, and 51.8.10.2).
          (if (twice names).isEmpty then [] else [⟨"51.8.6", "a component is named twice"⟩]) ++
          (if !(parent.kind matches .sequence _) || names == (members.all.map (·.name)).filter names.contains then [] else
            [⟨"51.8.6", "the components are not in their order"⟩]) ++
          (if isChoice && 1 < (all.filter fun (_, _, demand) => demand matches some .present).length then [⟨"51.8.10.2", "two alternatives are PRESENT"⟩] else []) ++
          all.flatMap fun (name, by_, demand) => match members.all.find? (·.name == name) with
          | none => [⟨"51.8.6", s!"`{name}` is no component"⟩]
          | some one =>
            -- A word on a component's presence is for one that can be left out (X.680, 51.8.10.1), and OPTIONAL is none for a choice (51.8.10.2).
            (match demand with
              | none => []
              | some demand => if isChoice then (if demand matches .optional then [⟨"51.8.10.2", s!"the alternative `{name}` is OPTIONAL"⟩] else [])
                else if one.presence matches .optional then [] else [⟨"51.8.10.1", s!"`{name}` has a word on its presence and is not OPTIONAL"⟩]) ++
            match by_, componentForm spec spec.fuel one with
            | some by_, .ok inner => wrongConstraint spec fuel scope inner by_
            | _, .error why => [why]
            | none, _ => []
    | .pattern written => allows .pattern ++
        match valueOf spec spec.fuel scope { kind := .string "UniversalString", tags := [], builtin := "" } written with
        | .ok (.string codes) => if (Regex.read (characterNamed spec spec.fuel scope) (codes.map Char.ofNat)).isSome then [] else
            [⟨"A.2", "this is no regular expression"⟩]
        | .ok _ => [⟨"51.9.2", "the pattern is no string"⟩]
        | .error why => [why]
    | .settings text => if !parent.kind.isTime then [⟨"51.1", "SETTINGS is not for this type"⟩]
        else if ((readSettings text).any areSettings) then [] else [⟨"51.10.3", "these settings can't stand together"⟩]
where
  /-- Whether all values of the parent are durations (X.680, 38.4.4 and 51.1, sentence 40). -/
  isDurations : Bool :=
    let isDurationSettings (text : String) : Bool := match readSettings text with
      | some own => own.lookup "Basic" == some "Interval" && own.lookup "Interval-type" == some "D"
      | none => false
    -- Settings that say it, alone or in an intersection with what is being looked at.
    let rec says : Elements → Bool
      | .settings text => isDurationSettings text
      | .intersection a b => says a || says b
      | _ => false
    parent.kind matches .duration || parent.constraints.any (fun (_, .mk constraint _) => match constraint with
      | .subtype root _ => says root
      | _ => false)
  /-- An end of a range in an alphabet has one character (X.680, 51.4.4, sentence 4). -/
  oneCharacter (written : Written) : List Fault :=
    match valueOf spec spec.fuel scope { parent with constraints := [] } written with
    | .ok (.string codes) => if codes.length = 1 then [] else [⟨"51.4.4", "an end has more than one character"⟩]
    | _ => []
  /-- A range of times (X.680, 51.11 to 51.13): between durations (X.680, 51.11.2), between dates and times of a day (X.680, 51.12.2), or between
  whole numbers, which are recurrences (X.680, 51.13.2), and both ends alike (X.680, 51.11.3, 51.12.3 and 51.12.4). -/
  wrongTimeRange (low high : Option Written) : List Fault :=
    let ends := (low.toList ++ high.toList).map fun written => valueOf spec spec.fuel scope { parent with constraints := [] } written
    let isNumber := (low.toList ++ high.toList).all fun written => (intOf spec spec.fuel scope [] written).isOk
    if isNumber then []
    else (ends.flatMap fun
      | .error why => [why]
      | .ok (.time (.interval (.length _))) | .ok (.time (.point _)) => []
      | .ok _ => [⟨"51.12.2", "an end is no date, time of a day or duration"⟩]) ++
      match ends with
      | [.ok (.time (.interval (.length a))), .ok (.time (.interval (.length b)))] =>
        if a.canonical.isAlike b.canonical then [] else [⟨"51.11.3", "the ends are durations of other components or accuracies"⟩]
      | [.ok (.time a), .ok (.time b)] =>
        if !a.isAlike b && (Time.isAlike a b || ["Basic", "Date", "Year", "Time", "Local-or-UTC", "Interval-type", "SE-point", "Recurrence"].all fun name =>
          a.setting? name == b.setting? name) then [⟨"51.12.4", "the ends have other differences from UTC"⟩]
        else if a.isAlike b then [] else [⟨"51.12.3", "the ends have other settings"⟩]
      | _ => []
  /-- Demands on a duration that no duration meets (X.680, 38.4.4.3, sentences 2 and 3): weeks with another component, or none at all. -/
  wrongDuration (isPartial : Bool) (all : List (String × Option Constraint × Option Demand)) : List Fault :=
    let parts := all.filter (·.1 != "fractional-part")
    let isNeeded (one : String × Option Constraint × Option Demand) : Bool := one.2.2 matches some .present || one.2.2.isNone && !isPartial
    let isAbsent (one : String × Option Constraint × Option Demand) : Bool := one.2.2 matches some .absent
    (if parts.any (fun one => one.1 == "weeks" && isNeeded one) && parts.any (fun one => one.1 != "weeks" && isNeeded one) then
      [⟨"38.4.4.3", "weeks stand with another component"⟩] else []) ++
    if !isPartial && parts.all isAbsent || isPartial && (parts.filter isAbsent).length = 7 then
      [⟨"38.4.4.3", "no component is left"⟩] else []
  notNegative : Scope × Constraint := (default, .mk (.subtype (.range (some [⟨"", "0", .number "0"⟩]) false none false) none) none)
  /-- A value is one of the parent's root, with all that is inside of it. Where `@` leads out of the parent, nothing is asked of it (X.682, 10.17). -/
  isIn (written : Written) (value : Val) : List Fault :=
    match (do return (← permits spec spec.fuel [] parent value).inRoot && (← belongs spec spec.fuel [Around.outside] parent value)) with
    | .ok isThere =>
      -- What the parent type has got is one of its values, and may not stand here either (X.680, 50.8 and 50.11).
      let isAdded := (belongs spec spec.fuel [Around.outside] parent value).toOption == some true
      if isThere then []
      else if isAdded then [⟨"50.8", s!"`{(write written).trimAscii}` was added to the parent type, so no set of its values has it"⟩]
      else [⟨"50.10", s!"`{(write written).trimAscii}` is no value of the parent type"⟩]
    | .error why => [why]
  real : Option (Members × Bool) := realType.bind fun type => match form spec spec.fuel (.mk (ownModule .explicit) []) type with
    | .ok it => match it.kind with
      | .sequence members => some (members, false)
      | _ => none
    | .error _ => none
  members? (own : Form) : Option (Members × Bool) := match own.kind with
    | .sequence members | .set members => some (members, false)
    | .choice members => some (members, true)
    | .real => real
    | kind => (if kind.isTime then durationType.map fun type => (Scope.mk (ownModule .automatic) [], type) else kind.associated?).bind fun (place, inner) =>
        match form spec spec.fuel place inner with
        | .ok it => match it.kind with
          | .sequence members => some (members, false)
          | _ => none
        | .error _ => none

/-- What is wrong with a constraint on a type that has those before it. -/
def wrongConstraint (spec : Spec) (fuel : Nat) (scope : Scope) (parent : Form) (own : Constraint) : List Fault :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    let .mk constraint exception := own
    -- A table inside counts, too, at any depth, which is written as a set of values: `({S})` where the type there is a field of a class (X.680, 51.8.3).
    -- The walk takes the type along: a component's own at WITH COMPONENTS, the inner type at WITH COMPONENT.
    let isTableOn (type : Form) (by_ : Constraint) : Bool := match by_ with
      | .mk (.relation ..) _ => true
      | .mk (.subtype (.one written) _) _ => type.isTable spec spec.fuel scope written
      | _ => false
    let rec hasTableIn : (fuel : Nat) → Form → Elements → Bool
      | 0, _, _ => false
      | fuel + 1, type, own => match own with
        | .components _ all =>
          let members := match type.kind with
            | .sequence own | .set own | .choice own => own.all
            | _ => []
          all.any fun (name, by_, _) => match by_, (members.find? (·.name == name)).bind fun one => (componentForm spec spec.fuel one).toOption with
            | some by_, some inner => isTableOn inner by_ || match by_ with
              | .mk (.subtype root _) _ => hasTableIn fuel inner root
              | _ => false
            | _, _ => false
        | .component by_ => match type.kind with
          | .sequenceOf _ place of | .setOf _ place of => match form spec spec.fuel place of with
            | .ok inner => isTableOn inner by_ || match by_ with
              | .mk (.subtype root _) _ => hasTableIn fuel inner root
              | _ => false
            | .error _ => false
          | _ => false
        | .union a b | .intersection a b | .except a b => hasTableIn fuel type a || hasTableIn fuel type b
        | _ => false
    let hasTable : Elements → Bool := hasTableIn spec.fuel parent
    (match constraint with
    | .subtype root more => wrongElements spec fuel scope parent false root ++
        -- With a constraint inside that is no set of values, there is only that one element (X.680, 51.8.3).
        (if (more.isSome || !(root matches .component _ | .components ..)) && (root.hasGeneral spec.fuel || hasTable root) then
          [⟨"51.8.3", "an inner constraint with a table, contents or a comment stands in arithmetic of sets"⟩] else []) ++ (match more with
        | some (some more) => wrongElements spec fuel scope parent false more
        | _ => []) ++
        []
    | .relation objects _ => if parent.field?.isSome then wrongTable spec scope parent objects "X.682, 10.15"
      else [⟨"X.682, 10.1", "a table is not for this type"⟩]
    | .contents type by_ =>
      (match parent.kind with
        | .octetString | .bitString [] => []
        | .bitString _ => [⟨"X.682, 11.3", "the bits have names"⟩]
        | _ => [⟨"X.682, 11.3", "these are no bits or octets"⟩]) ++
      let rules := by_.map (valueOf spec spec.fuel scope { kind := .objectIdentifier, tags := [universal 6], builtin := "ObjectIdentifierType", base := (default, .objectIdentifier) })
      (match type.map (form spec spec.fuel scope) with
        | some (.error why) => [why]
        | some (.ok inner) =>
          -- By which other rules something is encoded says nothing of its octets here (X.690, 12.2 to 12.4).
          let isByOthers := match rules with
            | none => false
            | some (.ok (.arcs own)) => (Ber.Rules.named? own).isNone
            | some _ => true
          if !isByOthers && hasNoRoom spec parent inner then
            [⟨if by_.isNone then "X.682, 11.4" else "X.682, 11.6", "no value of the type has room in the string that contains it"⟩] else []
        | none => []) ++
      match rules with
        | some (.error why) => [why]
        | _ => []
    | .user all => all.flatMap wrongParameter) ++
    -- An exception identifier is for what can be added, for a parameter of the assignment in the constraint, and for what a comment says (X.680, 49.6,
    -- sentence 4).
    (let isMarked := match constraint with
        | .subtype _ more => more.isSome
        | .user _ => true
        | _ => false
      let isDummy := (Constraint.written spec.fuel own).any fun token => scope.actual.any (·.1 == token.text)
      if exception.isSome && !isMarked && !isDummy then [⟨"49.6", "an exception identifier stands where nothing can be added"⟩] else []) ++
    (if parent.builtin == "InstanceOfType" && (constraint matches .user _ | .contents .. | .relation _ (_ :: _)) then
      [⟨"X.682, A.2", "only a table of objects can stand on INSTANCE OF"⟩] else []) ++
    match exception.map (exceptionValue spec scope) with
      | some (.error why) => [why]
      | _ => []
where
  /-- A parameter of a constraint that only a comment says (X.682, 9.3): behind a type a value of it, behind a class an object of it, and else a set of
  objects, a type or a class. -/
  wrongParameter : Option Written × Written → List Fault
    | (some governor, own) => match readType governor with
      | some type => match classNamed spec spec.fuel scope (referenceOf governor).1 (referenceOf governor).2 with
        | .ok of => (match objectOf spec spec.fuel scope of "" own with | .ok _ => [] | .error why => [why])
        | .error _ => match (do valueOf spec spec.fuel scope (← form spec spec.fuel scope type) own) with
          | .ok _ => []
          | .error why => [why]
      | none => [⟨"X.682, 9.3", "a parameter is governed by no type and no class"⟩]
    | (none, own) =>
      let isObjects := (objectsNamed spec spec.fuel scope own).isOk
      let isClass := (classNamed spec spec.fuel scope (referenceOf own).1 (referenceOf own).2).isOk
      let isType := match readType own with
        | some type => (form spec spec.fuel scope type).isOk
        | none => false
      if isObjects || isClass || isType then [] else [⟨"X.682, 9.3", "a parameter is no set of objects, type or class"⟩]
end

/-- What is wrong with a type's constraints, one after the other; none stands behind one on contents (X.682, 11.3, sentence 2). -/
def wrongConstraints (spec : Spec) (own : Form) : List Fault :=
  own.constraints.zipIdx.flatMap fun ((scope, by_), i) =>
    let before := own.constraints.take i
    wrongConstraint spec spec.fuel scope { own with constraints := before } by_ ++
      if before.any fun (_, .mk constraint _) => constraint matches .contents .. then
        [⟨"X.682, 11.3", "a constraint stands behind one on contents"⟩] else []

/-- Whether a value shows that not all values of a type are ones of another (X.680, C.6.4): it belongs to the first type and not to the other one. -/
def hasOther (spec : Spec) (own other : Form) : Bool :=
  ((own.samples? spec).getD [] ++ (other.samples? spec).getD []).any fun value =>
    (belongs spec spec.fuel [] own value).toOption == some true && (belongs spec spec.fuel [] other value).toOption == some false

/-- spec 063 FR8: a type that is refused for a set of values has one that the governor has not (X.680, C.6.4). -/
theorem not_allMap_of_hasOther {spec : Spec} {own other : Form} (h : hasOther spec own other = true) : ¬ AllMap spec own other := by
  intro ⟨_, all⟩
  simp only [hasOther, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨value, _, isOne, isNone⟩ := h
  have said {own : Result Bool} {answer : Bool} (h : own.toOption = some answer) : own = .ok answer := by
    cases own <;> simp_all [Except.toOption]
  have := all value (said isOne)
  rw [said isNone] at this
  simp at this

/-- spec 063 FR8: what is given for a set of values and isn't refused has only values of the governor (X.680, C.6.4), where all values of the type can be tried: it is a truth value, NULL or an
enumeration that can't get more, and for each of its values the program can say whether the governor has it. -/
theorem allMap_of_tried {spec : Spec} {own other : Form} (few : own.kind = .boolean ∨ own.kind = .null ∨ ∃ root, own.kind = .enumerated root none)
    (same : haveMappings spec spec.fuel own other = .ok true)
    (known : ∀ value ∈ (own.samples? spec).getD [], (belongs spec spec.fuel [] other value).toOption.isSome) (tried : hasOther spec own other = false) : AllMap spec own other := by
  refine ⟨same, fun value isOne => ?_⟩
  have isThere : value ∈ (own.samples? spec).getD [] := by
    have takes := takes_of_belongs isOne
    rcases few with kind | kind | ⟨root, kind⟩ <;> rw [kind] at takes <;> clear known tried <;> cases value <;>
      first
        | (simp_all [Kind.takes, Form.samples?]; done)
        | (rename_i one; cases one <;> simp_all [Kind.takes, Kind.hasTime])
  have says := known value isThere
  have never : ¬ ((belongs spec spec.fuel [] own value).toOption == some true && (belongs spec spec.fuel [] other value).toOption == some false) = true := by
    have := tried
    simp only [hasOther, List.any_eq_false] at this
    exact this value (List.mem_append_left _ isThere)
  cases answer : belongs spec spec.fuel [] other value with
  | error why => simp [answer, Except.toOption] at says
  | ok isIn => cases isIn with
    | true => rfl
    | false => simp [isOne, answer, Except.toOption] at never

/-- A construction around a place in a type as it is written (X.682, 10.10), and the component by which the place is in it. -/
structure Level where
  type : Ty
  below : Option String

/-- A type without tags, instructions and constraints. -/
def Ty.bare : Ty → Ty
  | .tagged _ _ _ _ of | .instructed _ _ of | .constrained of _ => of.bare
  | own => own

/-- The components that are written in a type. -/
def Ty.components (own : Ty) : List (String × Ty) :=
  match own.bare with
  | .sequence (.mk first more last _) | .set (.mk first more last _) | .choice (.mk first more last _) =>
    (partsOf (first ++ more.getD [] ++ last.getD [])).map fun (name, type, _) => (name, type)
  | _ => []

/-- The class of whose fields a type is one, whatever names it has, by its key (X.681, 14.1 and 14.4): `.ok none` when it is none. -/
def classOfField (spec : Spec) (own : Form) : Result (Option String) :=
  match own.field? with
  | some _ => do return some (← own.classOf spec spec.fuel).key
  | none => .ok none

/-- What is wrong with one reference behind `@` (X.682, 10.8 to 10.10 and 10.13 to 10.15). `of` is the type that has the constraint, `set` its set of objects
and `around` what it is written in, the innermost first. -/
def wrongAt (spec : Spec) (scope : Scope) (around : List Level) (of : Ty) (set : Written) (level : Option Nat) (names : List String) : List Fault :=
  let isStructured (own : Level) : Bool := own.type.bare matches .sequence _ | .set _ | .choice _
  let from_ : Option Nat := match level with
    | none => ((around.zipIdx.filter fun (own, _) => isStructured own).getLast?).map (·.2)
    | some n => (around.findIdx? fun own => own.type.bare matches .sequence _ | .set _).map (· + n)
  -- (X.682, 10.10, sentences 5 and 6)
  let isInside := around.any fun own => own.type.bare matches .sequence _ | .set _
  match from_.bind fun i => (around[i]?).map (i, ·) with
  | none => [⟨"X.682, 10.10", "no construction is so many levels up"⟩]
  | some (i, start) =>
    if !isInside then [⟨"X.682, 10.10", "the reference is in no set or sequence"⟩]
    else
      -- The way down to the constraint itself, for alternatives of the same choice (X.682, 10.14).
      let own := ((around.take (i + 1)).reverse).map (·.below)
      let rec follow (type : Ty) (own : List (Option String)) : List String → Except Fault Ty
        | [] => .ok type
        | name :: more => match type.components.lookup name with
          | none => .error ⟨"X.682, 10.9", s!"`{name}` is no component that is written there"⟩
          | some inner =>
            let isSame := own.head? == some (some name)
            if (type.bare matches .choice _) && !own.isEmpty && !isSame then
              .error ⟨"X.682, 10.14", s!"`{name}` is another alternative of the same choice"⟩
            else if !more.isEmpty && inner.components.isEmpty then .error ⟨"X.682, 10.8", s!"`{name}` has no components"⟩
            else follow inner (if isSame then own.drop 1 else []) more
      match follow start.type own names with
      | .error why => [why]
      | .ok found =>
        -- (X.682, 10.15). A name of such a type is one, too; the sets are the same when all names in them stand for the same.
        match (do
          let found ← form spec spec.fuel scope found
          return (found, ← classOfField spec found, ← classOfField spec (← form spec spec.fuel scope of))) with
        | .error why => if why.isMissing then [] else [why]
        | .ok ((inner : Form), theirs, ours) =>
          let field : List String := match inner.field? with
            | some (_, _, field) => field
            | none => []
          let isType := match (do fieldAt spec spec.fuel (← inner.classOf spec spec.fuel) field) with
            | .ok (_, .type ..) => true
            | _ => false
          if theirs.isNone || theirs != ours then [⟨"X.682, 10.15", s!"`{names}` is no field of the same class"⟩]
          -- (X.682, 10.15, sentence 3)
          else if isType then [⟨"X.682, 10.15", s!"`{names}` is a type field, and no value or set of values"⟩]
          else
            let tables := inner.constraints.filterMap fun (place, by_) => by_.table?.map (namesHere spec spec.fuel place)
            if tables.contains (namesHere spec spec.fuel scope (inside set)) then []
            else [⟨"X.682, 10.15", s!"`{names}` is not constrained by the same set of objects"⟩]

/-- What is wrong with the references behind `@` in a type as it is written. -/
def wrongRelations (spec : Spec) (scope : Scope) : (fuel : Nat) → (around : List Level) → Ty → List Fault
  | 0, _, _ => []
  | fuel + 1, around, own => match own with
    | .constrained of (.mk constraint _) =>
      (match constraint with
        | .relation objects at_ => at_.flatMap fun (level, names) => wrongAt spec scope around of objects level names
        | _ => []) ++ wrongRelations spec scope fuel around of
    | .tagged _ _ _ _ of | .instructed _ _ of | .selection _ of => wrongRelations spec scope fuel around of
    | .sequence _ | .set _ | .choice _ => own.components.flatMap fun (name, type) => wrongRelations spec scope fuel (⟨own, some name⟩ :: around) type
    | .sequenceOf name of | .setOf name of => wrongRelations spec scope fuel (⟨own, name⟩ :: around) of
    | _ => []

/-- What is wrong with what a type with parameters is given (X.683, 8.12; X.680, C.6.3 and C.6.4): a value is one of the type that governs its parameter,
and so are all values of a set of values. -/
def wrongArguments (spec : Spec) (scope : Scope) (module : Module) (own : Assignment) (actual : List Written) : List Fault :=
  match own.parameters, bind? scope module own (some actual) with
  | some parameters, some inside => (parameters.zip actual).flatMap fun (one, written) => match one.governor with
    | none => []
    | some governor =>
      let (name, arguments) := referenceOf governor
      if (classNamed spec spec.fuel inside name arguments).isOk then []
      else match (readType governor).map (form spec spec.fuel inside) with
        | some (.ok type) =>
          if isIdentifier one.name then match valueOf spec spec.fuel scope type written with
            | .error why => [⟨"X.683, 8.12", s!"what `{one.name}` is given is no value of its type: {why.what}"⟩]
            | .ok value => match belongs spec spec.fuel [Around.outside] type value with
              | .ok isIn => if isIn then [] else [⟨"X.683, 8.12", s!"what `{one.name}` is given is no value of its type"⟩]
              | .error why => [why]
          else match readValueSet written with
            | some (root, more) => wrongConstraint spec spec.fuel scope type (.mk (.subtype root more) none)
            | none => match (readType written).map (form spec spec.fuel scope) with
              | some (.ok other) => match haveMappings spec spec.fuel other type with
                | .ok true => if hasOther spec other type then [⟨"C.6.4", s!"what `{one.name}` is given has values that its type has not"⟩] else []
                | _ => [⟨"X.683, 8.12", s!"what `{one.name}` is given is of another type"⟩]
              | _ => [⟨"X.683, 9.6", s!"what `{one.name}` is given is no set of values"⟩]
        | some (.error why) => [why]
        | none => [⟨"X.683, 8.3", s!"`{one.name}` is governed by no type and no class"⟩]
  | _, _ => []

/-- That the governor of a parameter is a type whose values can all be given for it (X.683, 8.13; X.680, C.6.5): whatever value of it is given, nothing is
wrong with the type then. -/
def IsLegalGovernor (spec : Spec) (module : Module) (own : Assignment) (i : Nat) : Prop :=
  ∀ (actual : List Written) (type : Ty) (inside : Scope), own.meaning = .type type → bind? (.mk module []) module own (some actual) = some inside →
    (∀ j, j ≠ i → actual[j]? = some openParameter) → wrongArguments spec (.mk module []) module own actual = [] →
      ∃ it, form spec spec.fuel inside type = .ok it ∧ wrongConstraints spec it = []

/-- spec 063 FR8: what is given for a parameter alone and is right by its governor shows, where the type is wrong with it, that the governor is none that can stand there
(X.683, 8.13; X.680, C.6.5). -/
theorem not_isLegalGovernor_of_wrong {spec : Spec} {module : Module} {own : Assignment} {i : Nat} {actual : List Written} {type : Ty} {inside : Scope} {it : Form}
    (says : own.meaning = .type type) (bound : bind? (.mk module []) module own (some actual) = some inside)
    (alone : ∀ j, j ≠ i → actual[j]? = some openParameter) (given : wrongArguments spec (.mk module []) module own actual = [])
    (made : form spec spec.fuel inside type = .ok it) (wrong : wrongConstraints spec it ≠ []) : ¬ IsLegalGovernor spec module own i := by
  intro legal
  obtain ⟨other, same, none⟩ := legal actual type inside says bound alone given
  rw [made] at same
  cases same
  exact wrong none

mutual
/-- The types that are written in a constraint: a contained one, what bits or octets contain, one that stands alone, and that of an exception identifier (X.680, 51.3.1,
51.6.1 and 53.2; X.682, 11.1). A bare name is none that is written there, nor is what an object has in a field, which can be a value (X.681, 15.5). -/
def Constraint.types : (fuel : Nat) → Constraint → List Ty
  | 0, _ => []
  | fuel + 1, .mk constraint exception =>
    (match constraint with
      | .subtype root more => root.types fuel ++ match more with
        | some (some more) => more.types fuel
        | _ => []
      | .contents (some type) _ => [type]
      | _ => []) ++ (exception.bind fun own => (exceptionType? own).bind fun n => readType (own.take n)).toList

def Elements.types : (fuel : Nat) → Elements → List Ty
  | 0, _ => []
  | fuel + 1, own => match own with
    | .includes type => [type]
    | .one written => match readType written with
      | some (.defined _ none) | some (.field ..) | none => []
      | some type => [type]
    | .size by_ | .alphabet by_ | .component by_ => by_.types fuel
    | .components _ all => all.flatMap fun (_, by_, _) => (by_.map (·.types fuel)).getD []
    | .union a b | .intersection a b | .except a b => a.types fuel ++ b.types fuel
    | _ => []
end

/-- What is wrong with a type where it is written, and with the types inside of it that are written there: its parts, those of its constraints, and what a name with
parameters is given. A name alone is a type of its own, which is looked at where it is assigned. What a name with parameters stands for is looked at once for all that it
is given, which the state keeps. `path` are the assignments that it came through: where one comes again with more than a parameter, that is wrong by itself and goes on without
end (X.683, 8.7), so nobody follows it. -/
def wrongType (spec : Spec) : (fuel : Nat) → (path : List (String × String)) → Scope → Ty → StateM (List String) (List Fault)
  | 0, _, _, _ => return []
  | fuel + 1, path, scope, own => do
    let here : List Fault := match form spec spec.fuel scope own with
      | .error why => [why]
      | .ok it =>
        let tags := if own matches .sequence _ | .set _ | .choice _ then wrongTags spec spec.fuel it.kind else .ok []
        (match tags with | .ok all => all | .error why => [why]) ++ if own matches .constrained .. then
          let found := wrongConstraints spec it
          found ++ if found.isEmpty && isEmptyType spec it then [⟨"49.7", "no value is left"⟩] else []
        else []
    -- The table on INSTANCE OF is one on both of its components (X.682, A.2 and A.3).
    let instanceOf : List Fault := match own with
      | .constrained .. => match form spec spec.fuel scope own with
        | .ok it => match it.builtin, it.kind with
          | "InstanceOfType", .sequence members => ((members.first.take 1).flatMap fun one => match componentForm spec spec.fuel one with
            | .ok inner => wrongConstraints spec inner
            | .error why => [why])
          | _, _ => []
        | .error _ => []
      | _ => []
    let exception : List Fault := match own.exception?.map (exceptionValue spec scope) with
      | some (.error why) => [why]
      | _ => []
    let defaults : List Fault := match own with
      | .sequence (.mk first more last _) | .set (.mk first more last _) =>
        (partsOf (first ++ more.getD [] ++ last.getD [])).filterMap fun (name, type, presence) => match presence with
          -- A default is a value of its type (X.680, 25.12).
          | .default written => match form spec spec.fuel scope type with
            | .ok inner => match valueOf spec spec.fuel scope inner written with
              -- And of its constraints (X.680, 25.12 and C.7.7).
              -- A table in it whose `@` leads out of it, at any depth, is asked where the value of the sequence is there, which a default alone is not
              -- (X.682, 10.17 and 10.18): the outside stands for what is missing.
              | .ok value => match belongs spec spec.fuel [Around.outside] inner value with
                | .ok true => (wrongDigits spec spec.fuel scope inner written).head?
                | .ok false => some ⟨"25.12", s!"the default of `{name}` is no value of its type"⟩
                | .error why => some why
              | .error why => some ⟨"25.12", s!"the default of `{name}` is no value: {why.what}"⟩
            | .error _ => none
          | _ => none
      | _ => []
    -- What a name with parameters stands for is looked at with what they are given (X.683, 9.7).
    let instance_ : List Fault ← match own with
      | .defined name (some arguments) => match spec.find? scope name with
        | some (.assigned module found) => do
          let (key, place) := (s!"{module.name}.{found.name}{argumentsHere spec scope (some arguments)}", (module.name, found.name))
          let isGrowing := path.contains place && arguments.any fun written => written.length != 1 && written.any fun token => scope.actual.any (·.1 == token.text)
          if (← get).contains key || isGrowing then pure [] else
            modify (key :: ·)
            match bind? scope module found (some arguments), found.meaning with
            | some inside, .type type => do
              let given ← ((found.parameters.getD []).zip arguments).mapM fun (one, written) => match one.governor, readType written with
                | none, some type => if (classNamed spec spec.fuel scope (referenceOf written).1 (referenceOf written).2).isOk then pure []
                    else wrongType spec fuel path scope type
                | _, _ => pure []
              return wrongArguments spec scope module found arguments ++ given.flatten ++ (← (type :: found.hidden).mapM (wrongType spec fuel (place :: path) inside)).flatten
            | _, _ => pure []
        | _ => pure []
      | _ => pure []
    let within := own.inner ++ (own.exception?.bind fun own => (exceptionType? own).bind fun n => readType (own.take n)).toList ++ match own with
      | .constrained _ by_ => by_.types spec.fuel
      | _ => []
    return here ++ instanceOf ++ exception ++ defaults ++ instance_ ++ (← within.mapM (wrongType spec fuel path scope)).flatten

/-- The same for a type that stands in an assignment, whatever that assigns. -/
def wrongTypeOf (spec : Spec) (scope : Scope) (own : Ty) : List Fault :=
  (wrongType spec spec.fuel [] scope own).run' []

/-- What is wrong with the types that are written in an assignment where nothing else comes to them: `Assignment.hidden`, and in one with parameters all those that need none of
these, for perhaps nobody gives it any. The class of a tag that is written is never the universal one, which is for the types of the text itself (X.680, 31.2.5). -/
def wrongHidden (spec : Spec) (module : Module) (own : Assignment) : List Fault :=
  (if hasUniversalTag own.written then [⟨"31.2.5", "a tag of the universal class is assigned"⟩] else []) ++
    (if own.parameters.isSome then own.closed else own.hidden).flatMap (wrongTypeOf spec (.mk module []))
where
  /-- Whether items have a tag of that class: a bracket, perhaps the name of an encoding, the class, and its number. The words of a class's syntax can stand in brackets, too,
  and have no number behind them (X.681, 10.2). -/
  hasUniversalTag : Written → Bool
    | [] => false
    | token :: more =>
      let behind : Written := match more with
        | _ :: colon :: rest => if colon.item == .sign ":" then rest else more
        | _ => more
      let items : List Item := (behind.take 3).map (·.item)
      (token.item == .sign "[" && match items with
        | .name "UNIVERSAL" :: .number _ :: _ | .name "UNIVERSAL" :: .name _ :: .sign "." :: _ => true
        | .name "UNIVERSAL" :: .name own :: _ => isIdentifier own
        | _ => false) || hasUniversalTag more

/-! ## Classes, objects and sets of them -/

/-- The names of the fields that a syntax has. -/
def syntaxFields : List SyntaxToken → List String
  | [] => []
  | .field name :: more => name :: syntaxFields more
  | .literal _ :: more => syntaxFields more
  | .optional own :: more => syntaxFields own ++ syntaxFields more

/-- The first items that a syntax can have at a place: a word, or the production of a field's setting (X.681, 10.12 b and c). -/
def firstOf (fields : List ClassField) : List SyntaxToken → List (String × Bool)
  | [] => []
  | .literal text :: _ => [(text, true)]
  | .field name :: _ => [(((fields.find? (·.name == name)).map ClassField.production).getD "", false)]
  | .optional own :: more => firstOf fields own ++ firstOf fields more

/-- Items with which a setting of a production can begin, for what a syntax can't tell apart (X.681, 10.12 b): a brace, a name of either kind, a number, a
string, a field, a word of the notation. -/
def startItems : List Token :=
  let sign (text : String) : Token := ⟨"", text, .sign text⟩
  let name (text : String) : Token := ⟨"", text, .name text⟩
  [sign "{", sign "(", sign "[", sign "-", name "a", name "A", name "INTEGER", name "TRUE", name "NULL", name "SEQUENCE", name "CHOICE",
   ⟨"", "1", .number "1"⟩, ⟨"", "\"a\"", .quoted "a"⟩, ⟨"", "'0'B", .bits "0"⟩, ⟨"", "'0'H", .hex "0"⟩, ⟨"", "&a", .field "a"⟩]

/-- Whether two productions can begin with the same item. -/
def canBeginAlike (a b : String) : Bool :=
  a == b || startItems.any fun token => table.canBegin a token && table.canBegin b token

/-- The words with which the groups around a place begin, from the innermost on. -/
abbrev GroupWords := List String

/-- What is wrong with a class's syntax: a word is none of those with which a setting can begin (X.681, 10.6), each field is there once (X.681, 10.9),
a group has a field (X.681, 10.12 a), no setting could be one of two fields (X.681, 10.12 b), and what follows a group that begins with a word, or a group in it
at any depth, is a word other than all theirs (X.681, 10.12 c). -/
def wrongSyntaxIn (fields : List ClassField) : (around : GroupWords) → (next : List SyntaxToken) → List SyntaxToken → List Fault
  | _, _, [] => []
  | around, next, .literal text :: more =>
    (if Gen.wordsThatBegin.contains (.name text) then [⟨"X.681, 10.6", s!"`{text}` is no word for a syntax"⟩] else []) ++ wrongSyntaxIn fields around next more
  | around, next, .field name :: more =>
    (if (fields.any (·.name == name)) then [] else [⟨"X.681, 10.9", s!"`&{name}` is no field"⟩]) ++ wrongSyntaxIn fields around next more
  | around, next, .optional own :: more =>
    -- What can stand behind this group: what follows it here, and else what follows the groups around it.
    let behind := firstOf fields (more ++ next)
    let starts := firstOf fields own
    let words := (starts.filterMap fun (text, isWord) => if isWord then some text else none) ++ around
    (if (syntaxFields own).isEmpty then [⟨"X.681, 10.12 a", "a group has no field"⟩] else []) ++
    (match starts with
      | (text, true) :: _ =>
        if behind.any fun (_, isWord) => !isWord then [⟨"X.681, 10.12 c", s!"behind the group with `{text}` stands a field"⟩]
        else if behind.any fun (other, isWord) => isWord && words.contains other then [⟨"X.681, 10.12 c", s!"`{text}` begins a group and what is behind it"⟩] else []
      -- A setting at the start of a group could be one of what follows it (X.681, 10.12 b).
      | (kind, false) :: _ => if behind.any fun (other, isWord) => !isWord && canBeginAlike kind other then
          [⟨"X.681, 10.12 b", "a setting could be one of two fields"⟩] else []
      | [] => []) ++
    wrongSyntaxIn fields (if starts.head?.any (·.2) then words else around) (more ++ next) own ++ wrongSyntaxIn fields around next more

def wrongSyntax (fields : List ClassField) (own : List SyntaxToken) : List Fault := wrongSyntaxIn fields [] [] own

/-- Whether links that an object can't be without lead from a class back to one of these (X.681, 9.15). -/
def needsItsClass (spec : Spec) : (fuel : Nat) → (seen : List String) → Class → Bool
  | 0, _, _ => false
  | fuel + 1, seen, own => own.own.fields.any fun field => match field with
    | .object _ link .required | .objectSet _ link .required => match classNamed spec spec.fuel own.scope link none with
      | .ok other => seen.head? == some other.key || !seen.contains other.key && needsItsClass spec fuel (seen ++ [other.key]) other
      | .error _ => false
    | _ => false

/-- Whether all links of a path of fields are object fields (X.681, 9.8 and 9.10, sentence 3). -/
def isObjectPath (spec : Spec) : Class → List String → Bool
  | _, [] | _, [_] => true
  | of, link :: more => match of.field? link with
    | some (.object _ next _) => match classNamed spec spec.fuel of.scope next none with
      | .ok other => isObjectPath spec other more
      | .error _ => true
    | _ => false

/-- The objects that one needs: those that it links to, and those of the sets that it has. -/
def Object.needed (spec : Spec) (own : Object) : List Object :=
  own.of.own.fields.flatMap fun field => match field, own.setting? field.name with
    | .object _ link _, some (.written scope written) =>
      (do objectOf spec spec.fuel scope (← classNamed spec spec.fuel own.of.scope link none) "" written).toOption.toList
    | .objectSet _ link _, some (.written scope written) =>
      match (do objectsOf spec spec.fuel scope (← classNamed spec spec.fuel own.of.scope link none) written) with
      | .ok all => all.all
      | .error _ => []
    | _, _ => []

/-- The name of an object with parameters, without what it is given; none for any other. -/
def Object.instance? (own : Object) : Option String :=
  let name := own.key.toList.takeWhile (· != '{')
  if name.isEmpty || name.length = own.key.length then none else some (String.ofList name)

/-- Whether an object needs itself: it is one of those that it needs, or that these need, and so on (X.681, 11.2 and 12.2). Each is looked at once. One with parameters that comes
back with others is as wrong (X.683, 8.6, sentence 3), and would go on without end; so each has the names of those with it that it came through. -/
def needsItself (spec : Spec) (own : Object) : Bool :=
  go (spec.fuel * spec.fuel) [] ((own.needed spec).map (own.instance?.toList, ·))
where
  go : (fuel : Nat) → (seen : List String) → List (List String × Object) → Bool
    | 0, _, _ => true
    | _, _, [] => false
    | fuel + 1, seen, (through, one) :: more =>
      one.key == own.key || if seen.contains one.key then go fuel seen more else
        one.instance?.any through.contains || go fuel (one.key :: seen) ((one.needed spec).map (one.instance?.toList ++ through, ·) ++ more)

/-- What is wrong with a set of values of the type that governs it (X.681, 11.7 c and 11.9). -/
def wrongValueSet (spec : Spec) (name : String) (scope : Scope) (written : Written) (type : Result Form) : List Fault :=
  match readValueSet written, type with
  | some (root, more), .ok type => wrongConstraint spec spec.fuel scope type (.mk (.subtype root more) none)
  | none, .ok _ => [⟨"X.681, 11.7", s!"`&{name}` has no set of values"⟩]
  | _, .error why => [why]

/-- Whether an object is written where it is used, or has parameters, so that no assignment by itself looks at it. -/
def Object.isWrittenHere (own : Object) : Bool :=
  own.key.toList.contains '{'

mutual
/-- What is wrong with an object of a class: each setting is what its field asks for (X.681, 11.7 to 11.9), also in the objects that are written inside of it. `path` are
the objects on the way here. -/
def wrongObjectIn (spec : Spec) (fuel : Nat) (path : List String) (own : Object) : List Fault :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    -- An object with parameters never comes back to itself (X.683, 8.6, sentence 3): where it does, that is wrong by itself.
    if path.contains own.key || own.instance?.any path.contains then [] else
    let path := own.key :: own.instance?.toList ++ path
    own.settings.flatMap fun (name, setting) => match own.of.field? name, setting with
    | some (.type ..), .type scope type => wrongTypeOf spec scope type
    | some (.value _ type _ _), .written scope written =>
      match (do
        let inner ← form spec spec.fuel own.of.scope type
        belongs spec spec.fuel [] inner (← valueOf spec spec.fuel scope inner written)) with
      | .ok true => []
      | .ok false => [⟨"X.681, 11.7", s!"`&{name}` is no value of its field's type"⟩]
      | .error why => if why.isMissing then [why] else [⟨"X.681, 11.7", s!"`&{name}`: {why.what} ({why.rule})"⟩]
    | some (.variableValue _ link _), .written scope written => match settingAt spec spec.fuel own link with
      | .ok (.type place type) => match (do
          let inner ← form spec spec.fuel place type
          belongs spec spec.fuel [] inner (← valueOf spec spec.fuel scope inner written)) with
        | .ok true => []
        | .ok false => [⟨"X.681, 11.8", s!"`&{name}` is no value of its type"⟩]
        | .error why => if why.isMissing then [why] else [⟨"X.681, 11.8", s!"`&{name}`: {why.what} ({why.rule})"⟩]
      | _ => [⟨"X.681, 11.8", s!"`&{name}` has no type"⟩]
    | some (.valueSet _ type _), .written scope written => wrongValueSet spec name scope written (form spec spec.fuel own.of.scope type)
    | some (.variableValueSet _ link _), .written scope written => match settingAt spec spec.fuel own link with
      | .ok (.type place type) => wrongValueSet spec name scope written (form spec spec.fuel place type)
      | _ => [⟨"X.681, 11.9", s!"`&{name}` has no type"⟩]
    | some (.object _ link _), .written scope written =>
      match (do objectOf spec spec.fuel scope (← classNamed spec spec.fuel own.of.scope link none) "" written) with
      | .ok other => if other.isWrittenHere then wrongObjectIn spec fuel path other else []
      | .error why => [why]
    | some (.objectSet _ link _), .written scope written =>
      match (do
        let of ← classNamed spec spec.fuel own.of.scope link none
        return (of, ← objectsOf spec spec.fuel scope of written)) with
      | .ok (of, others) => wrongObjectsIn spec fuel path of others
      | .error why => [why]
    | _, _ => [⟨"X.681, 11.7", s!"`&{name}` has another setting than its field"⟩]

/-- What is wrong with a set of objects: a field that is unique says which object it is, so no value of it is there twice (X.681, 3.4.8 and 9.7), only a marker
alone may leave it without an object (X.681, 12.3, sentence 5), and each object that is written in it is right, too. -/
def wrongObjectsIn (spec : Spec) (fuel : Nat) (path : List String) (of : Class) (own : Objects) : List Fault :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    let unique := of.own.fields.filterMap fun
      | .value name type true _ => some (name, type)
      | _ => none
    (if own.isNothing then [⟨"X.681, 12.3", "the set has no object"⟩] else []) ++
    (unique.flatMap fun (name, type) =>
      let values := own.all.filterMap fun one => match one.setting? name with
        | some (.written scope written) => (do valueOf spec spec.fuel scope (← form spec spec.fuel of.scope type) written).toOption
        | _ => none
      let isTwice := values.zipIdx.any fun (a, i) => (values.drop (i + 1)).any a.same
      if isTwice then [⟨"X.681, 9.7", s!"two objects have the same `&{name}`"⟩] else []) ++
    (own.all.filter Object.isWrittenHere).flatMap (wrongObjectIn spec fuel path)
end

def wrongObject (spec : Spec) (own : Object) : List Fault := wrongObjectIn spec spec.fuel [] own

/-- The same for a set, which nothing in it needs again (X.681, 12.2). -/
def wrongObjects (spec : Spec) (of : Class) (own : Objects) : List Fault :=
  wrongObjectsIn spec spec.fuel [] of own ++ if own.all.any (needsItself spec) then [⟨"X.681, 12.2", "an object of the set needs the set again"⟩] else []

/-- What is wrong with the definition of a class (X.681, 9.6 to 9.15, and 10). -/
def wrongClass (spec : Spec) (scope : Scope) (key : String) (own : ClassDefinition) : List Fault :=
  let names := own.fields.map ClassField.name
  let class_ : Class := ⟨key, scope, own⟩
  let given (name : List String) : Option (Given Ty) := match fieldAt spec spec.fuel class_ name with
    | .ok (_, .type _ given) => some given
    | _ => none
  -- A default is a setting of the field, held to what the field asks of a setting (X.681, 9.5 to 9.12 with 11.7 to 11.9).
  let defaults : List Fault := own.fields.flatMap fun field => match class_.default? field.name with
    | some setting => (wrongObject spec { key := "", of := class_, settings := [(field.name, setting)] }).map fun why =>
        { why with rule := match field with
          | .value .. => "X.681, 9.6" | .variableValue .. => "X.681, 9.8 b" | .valueSet .. => "X.681, 9.9"
          | .variableValueSet .. => "X.681, 9.10 b" | .object .. => "X.681, 9.11" | .objectSet .. => "X.681, 9.12" | .type .. => "X.681, 9.5" }
    | none => []
  -- Each link in the path of a variable type is an object field (X.681, 9.8 and 9.10, sentence 3).
  let links : List Fault := own.fields.flatMap fun
    | .variableValue name path _ | .variableValueSet name path _ =>
      if isObjectPath spec class_ path then [] else [⟨"X.681, 9.8", s!"the path of `&{name}` goes through what is no object field"⟩]
    | _ => []
  -- A field with a value or a set of values has no open type, also inside of it (X.681, 14.2 a and 14.4).
  let rec hasOpen : (fuel : Nat) → Scope → Ty → Bool
    | 0, _, _ => false
    | fuel + 1, place, type => match type with
      | .field .. => match form spec spec.fuel place type with
        | .ok inner => inner.kind.isOpenKind
        | .error _ => false
      | own => own.inner.any (hasOpen fuel place)
  let opens : List Fault := own.fields.flatMap fun
    | .value name type _ _ | .valueSet name type _ => if hasOpen spec.fuel scope type then [⟨"X.681, 14.2 a", s!"`&{name}` has any type in it"⟩] else []
    | _ => []
  (twice names).map (fun name => ⟨"X.681, 9.13", s!"`&{name}` stands there twice"⟩) ++ defaults ++ links ++ opens ++
  (own.fields.flatMap fun
    | .value name type isUnique given =>
      (if isUnique && given matches .default _ then [⟨"X.681, 9.6", s!"`&{name}` is unique and has a default"⟩] else []) ++
      wrongTypeOf spec scope type
    | .valueSet _ type _ => wrongTypeOf spec scope type
    | .variableValue name path has | .variableValueSet name path has => match given path with
      | none => [⟨"X.681, 9.8", s!"`&{name}` is governed by no type field"⟩]
      -- Where the type can be missing, the value can be missing (X.681, 9.8 a and 9.10 a), and a default has a default type (X.681, 9.8 b and 9.10 b).
      | some .optional => if has matches .optional then [] else [⟨"X.681, 9.8 a", s!"`&{name}` is not OPTIONAL as its type is"⟩]
      | some .required => if has matches .default _ then [⟨"X.681, 9.8 b", s!"`&{name}` has a default and its type has none"⟩] else []
      | some (.default _) => []
    | .object _ link _ | .objectSet _ link _ => match classNamed spec spec.fuel scope link none with
      | .error why => [why]
      | .ok _ => []
    | _ => []) ++
  -- A chain of links from a class to itself has one that can be missing (X.681, 9.15).
  (if needsItsClass spec spec.fuel [key] class_ then [⟨"X.681, 9.15", "an object of it needs another one without end"⟩] else []) ++
  match own.syntax_ with
  | none => []
  | some syntax_ =>
    let used := syntaxFields syntax_
    (names.filter (used.count · != 1)).map (fun name => ⟨"X.681, 10.9", s!"the syntax has `&{name}` {used.count name} times"⟩) ++ wrongSyntax own.fields syntax_

/-! ## Parameters -/

/-- The names in some items. -/
def namesIn (own : Written) : List String :=
  own.filterMap fun token => match token.item with
    | .name name => some name
    | _ => none

/-- Whether a name is used as a type in a tree, and whether it is used where no type can be: as a class or a set of objects before a field. What a
parameterized reference is given, and what stands between braces in a constraint, says neither (X.683, 8.5, sentences 2 to 4). -/
def usesOf (name : String) : (fuel : Nat) → Tree → Bool × Bool
  | 0, _ => (false, false)
  | fuel + 1, own =>
    if ["ActualParameterList", "Constraint", "Value", "ObjectSet", "ParameterList"].contains own.name then (false, false)
    else if own.name == "DefinedType" then (own.tokens.length = 1 && own.text == name, false)
    else if ["ObjectClassFieldType", "TypeFromObject", "ValueSetFromObjects", "InstanceOfType"].contains own.name then
      (false, own.tokens.any (·.item == .name name))
    else own.parts.foldl (fun (a, b) part => let (c, d) := usesOf name fuel part; (a || c, b || d)) (false, false)

/-- What is wrong with an assignment with parameters (X.683, 8). -/
def wrongParameters (own : Assignment) : List Fault :=
  match own.parameters with
  | none => []
  | some all =>
    let names := all.map (·.name)
    let body := (own.written.dropWhile (·.item != .sign "::=")).drop 1
    let governed := (all.filter (·.governor.isSome)).map (·.name)
    (twice names).map (fun name => ⟨"X.683, 8.3", s!"the parameter `{name}` stands there twice"⟩) ++
    -- Each is used (X.683, 8.6), where the governors and the type before `::=` count, too (X.683, 8.4).
    (names.filter fun name => !(namesIn (own.written.drop 2)).any (· == name) || (namesIn (own.written.drop 1)).count name < 2).map
      (fun name => ⟨"X.683, 8.6", s!"the parameter `{name}` is not used"⟩) ++
    -- One that governs has no governor itself (X.683, 8.3, sentence 13, and 8.9).
    (all.flatMap fun one => ((one.governor.map namesIn).getD []).filter governed.contains).map
      (fun name => ⟨"X.683, 8.9", s!"`{name}` governs and has a governor"⟩) ++
    -- Without a governor it is a type or a class, whose names begin with a capital letter (X.683, 8.3, sentence 10); with one the governor is a type,
    -- a class or another parameter without one (X.683, 8.3, sentences 11 to 13).
    (all.filterMap fun one => match one.governor with
      | none => if isIdentifier one.name then some ⟨"X.683, 8.3", s!"the parameter `{one.name}` has no governor"⟩ else none
      | some governor => if (readType governor).isSome || (readClass governor).isSome then none
          else some ⟨"X.683, 8.3", s!"`{one.name}` is governed by no type and no class"⟩) ++
    -- One name is not a type here and a class there (X.683, 8.5).
    (match table.parse "Assignment" own.written with
      | .ok tree => (names.filter fun name => usesOf name tree.fuel tree == (true, true)).map fun name =>
          (⟨"X.683, 8.5", s!"the parameter `{name}` is used as a type and as a class"⟩ : Fault)
      | .error _ => []) ++
    -- Its governor needs neither itself nor what is being defined (X.683, 8.11).
    (all.filter fun one => ((one.governor.map namesIn).getD []).any fun name => name == one.name || name == own.name).map
      (fun one => ⟨"X.683, 8.11", s!"the governor of `{one.name}` needs what is defined here"⟩) ++
    match body with
    | [token] => if names.contains token.text then [⟨"X.683, 8.10", "there is nothing but a parameter"⟩] else []
    | _ => []

/-- What a name of an assignment refers to in turn, by its items: each name in it that is no parameter of it, with the module that assigns it. -/
def references (spec : Spec) (module : Module) (own : Assignment) : List (Module × Assignment) :=
  let parameters := (own.parameters.getD []).map (·.name)
  ((namesIn ((own.written.dropWhile (·.item != .sign "::=")).drop 1)).eraseDups.filter (!parameters.contains ·)).filterMap fun name =>
    if isReserved name then none else spec.assigned? spec.fuel module name

/-- All that can be reached from an assignment by its references. -/
def reachable (spec : Spec) : (fuel : Nat) → (seen : List (String × String)) → List (Module × Assignment) → List (String × String)
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | fuel + 1, seen, (module, own) :: more =>
    let next := (references spec module own).filter fun (place, other) => !seen.contains (place.name, other.name) &&
      !more.any fun (a, b) => a.name == place.name && b.name == other.name
    reachable spec fuel (seen ++ next.map fun (place, other) => (place.name, other.name)) (more ++ next)

/-- Whether a comment stands before an item. -/
def Token.hasComment (own : Token) : Bool :=
  own.before.toList.any fun c => c == '-' || c == '/'

/-- The references in some items that give parameters, each with what it gives up to its own closing brace, and whether a comment stands before each of these or behind
it (X.683, 8.7). -/
def instancesIn : (fuel : Nat) → Written → List (String × List (Written × Bool))
  | 0, _ => []
  | _, [] => []
  | fuel + 1, token :: more =>
    let isOpen := more.head?.any (·.item == .sign "{")
    match token.item with
    | .name name =>
      if !isOpen || isReserved name then instancesIn fuel more
      else
        let list := more.take (closing more 0)
        (name, arguments (list.drop 1) 0 []) :: instancesIn fuel more
    | _ => instancesIn fuel more
where
  /-- How many items there are up to the brace that closes the first one. -/
  closing : Written → (depth : Nat) → Nat
    | [], _ => 0
    | token :: more, depth => match token.item with
      | .sign "{" => closing more (depth + 1) + 1
      | .sign "}" => if depth ≤ 1 then 1 else closing more (depth - 1) + 1
      | _ => closing more depth + 1
  /-- What stands between commas, up to the closing brace, each with whether a comment is right before or behind it. -/
  arguments : Written → (depth : Nat) → (now : Written) → List (Written × Bool)
    | [], _, now => if now.isEmpty then [] else [(now.reverse, false)]
    | token :: more, depth, now =>
      let ends : Written × Bool := (now.reverse, token.hasComment || now.getLast?.any Token.hasComment)
      match token.item with
      | .sign "{" => arguments more (depth + 1) (token :: now)
      | .sign "}" => if depth = 0 then [ends] else arguments more (depth - 1) (token :: now)
      | .sign "," => if depth = 0 then ends :: arguments more 0 [] else arguments more depth (token :: now)
      | _ => arguments more depth (token :: now)

/-- What is wrong with assignments with parameters that come back to themselves. A value, a set of values, an object or a set of objects never does
(X.683, 8.6, sentence 3). On the way round each parameter is given either just one parameter, with nothing else, or something without any (X.683, 8.7).
And a type or class comes back only through what is OPTIONAL, or a choice that has another alternative (X.683, 8.8). -/
def wrongCircles (spec : Spec) (module : Module) (own : Assignment) : List Fault :=
  match own.parameters with
  | none => []
  | some parameters =>
    let names := parameters.map (·.name)
    let far := governorsBack spec module own parameters
    far ++
    let reached := reachable spec spec.fuel [] [(module, own)]
    let key := (module.name, own.name)
    if !reached.contains key then []
    else
      let isValue := !(own.meaning matches .type _ | .class _)
      let body := (own.written.dropWhile (·.item != .sign "::=")).drop 1
      let bad := (instancesIn body.length body).filter fun (name, arguments) =>
        (match spec.assigned? spec.fuel module name with
          | some (place, other) => (reachable spec spec.fuel [] [(place, other)]).contains key || (place.name, other.name) == key
          | none => false) &&
        arguments.any fun (written, hasComment) => (written.length != 1 || hasComment) && (namesIn written).any names.contains
      (if isValue then [⟨"X.683, 8.6", s!"`{own.name}` refers to itself"⟩] else []) ++
      bad.map (fun (name, _) => ⟨"X.683, 8.7", s!"`{name}` is given more than a parameter on the way back to `{own.name}`"⟩) ++
      match own.meaning with
      | .type type => if needs spec spec.fuel [] module type key then [⟨"X.683, 8.8", s!"every value of `{own.name}` holds another one"⟩] else []
      | .class (.definition class_) => if needsClass spec spec.fuel [] module class_ key then [⟨"X.683, 8.8", s!"every object of `{own.name}` needs another one"⟩] else []
      | _ => []
where
  /-- Governors that need what is defined here, through other names (X.683, 8.11). -/
  governorsBack (spec : Spec) (module : Module) (own : Assignment) (parameters : List Parameter) : List Fault :=
    let names := parameters.map (·.name)
    parameters.filterMap fun one =>
      let uses := ((one.governor.map namesIn).getD []).filter fun name => !names.contains name && !isReserved name && name != own.name
      let isBack := (uses.filterMap (spec.assigned? spec.fuel module)).any fun start => (reachable spec spec.fuel [] [start]).contains (module.name, own.name)
      if isBack then some ⟨"X.683, 8.11", s!"the governor of `{one.name}` needs what is defined here"⟩ else none
  /-- Whether an object of a class can't be without what is named: through the fields that are not OPTIONAL (X.683, 8.8). -/
  needsClass (spec : Spec) : (fuel : Nat) → (seen : List (String × String)) → Module → ClassDefinition → (String × String) → Bool
    | 0, _, _, _, _ => false
    | fuel + 1, seen, module, own, key =>
      let through (name : String) : Bool := match spec.assigned? spec.fuel module name with
        | some (place, other) =>
          let next := (place.name, other.name)
          if next == key then true
          else if seen.contains next then false
          else match other.meaning with
            | .class (.definition own) => needsClass spec fuel (next :: seen) place own key
            | .class (.defined name _) => match spec.assigned? spec.fuel place name.name with
              | some (place, other) => (place.name, other.name) == key || match other.meaning with
                | .class (.definition own) => !seen.contains (place.name, other.name) && needsClass spec fuel ((place.name, other.name) :: next :: seen) place own key
                | _ => false
              | none => false
            | _ => false
        | none => false
      own.fields.any fun
        | .object _ link given | .objectSet _ link given => !(given matches .optional) && through link.name
        | _ => false
  /-- Whether a type can't be without what is named: through its components that have to be there, and through all alternatives of a choice. -/
  needs (spec : Spec) : (fuel : Nat) → (seen : List (String × String)) → Module → Ty → (String × String) → Bool
    | 0, _, _, _, _ => false
    | fuel + 1, seen, module, type, key => match type with
      | .sequence (.mk first _ last _) | .set (.mk first _ last _) => (partsOf (first ++ last.getD [])).any fun (_, type, presence) =>
          -- Only OPTIONAL lets it be without: a default is a value of the type, too (X.683, 8.8).
          !(presence matches .optional) && needs spec fuel seen module type key
      | .choice (.mk first more last _) =>
        let all := partsOf (first ++ more.getD [] ++ last.getD [])
        !all.isEmpty && all.all fun (_, type, _) => needs spec fuel seen module type key
      | .sequenceOf _ of | .setOf _ of | .tagged _ _ _ _ of | .instructed _ _ of | .constrained of _ | .selection _ of => needs spec fuel seen module of key
      | .defined name _ => match spec.assigned? spec.fuel module name.name with
        | some (place, other) =>
          let next := (place.name, other.name)
          if next == key then true
          else if seen.contains next then false
          else match other.meaning with
            | .type type => needs spec fuel (next :: seen) place type key
            | _ => false
        | none => false
      | _ => false

/-! ## All together -/

/-- What is wrong with an assignment without parameters. -/
def wrongAssignment (spec : Spec) (module : Module) (own : Assignment) : List Fault :=
  let scope := Scope.mk module []
  let body := (own.written.dropWhile (·.item != .sign "::=")).drop 1
  let say (what : Fault) : Fault := { what with what := s!"{module.name}.{own.name}: {what.what}" }
  let circular (it : Object) : List Fault := if needsItself spec it then [⟨"X.681, 11.2", "it needs itself"⟩] else []
  let found : List Fault := match own.meaning with
    | .type type =>
      match type, classFor spec spec.fuel scope "" (.defined (match type with | .defined name _ => name | _ => ⟨none, ""⟩) none) with
      | .defined .., .ok _ => []
      | _, _ => wrongTypeOf spec scope type ++ wrongRelations spec scope spec.fuel [] type
    | .value (.defined link none) written => match classNamed spec spec.fuel scope link none with
      | .ok of => match objectOf spec spec.fuel scope of s!"{module.name}.{own.name}" written with
        | .ok it => wrongObject spec it ++ circular it
        | .error why => [why]
      | .error _ => wrongValue scope (.defined link none) written
    | .value type written =>
      let found := wrongTypeOf spec scope type
      if found.isEmpty then wrongValue scope type written else found
    | .xmlValue text => match xmlAssigned spec spec.fuel scope text with
      | .error why => [why]
      | .ok (inner, value) => match belongs spec spec.fuel [] inner value with
        | .ok true => ((nodesOf text).map fun nodes => (nodes.filter (!·.isBlank)).flatMap fun one => wrongXmlDigits spec spec.fuel inner one.inside).getD []
        | .ok false => [⟨"16.2", "the value is not one of its type"⟩]
        | .error why => [why]
    | .valueSet (.defined link none) root more => match classNamed spec spec.fuel scope link none with
      | .ok of => match objectsOf spec spec.fuel scope of body with
        | .ok it => wrongObjects spec of it
        | .error why => [why]
      | .error _ => wrongTypeOf spec scope (.constrained (.defined link none) (.mk (.subtype root more) none))
    | .valueSet type root more => wrongTypeOf spec scope (.constrained type (.mk (.subtype root more) none))
    | .class (.definition it) => wrongClass spec scope s!"{module.name}.{own.name}" it
    -- A type whose name has no small letter can look like a class (X.683, 8.5, sentence 2).
    | .class (.defined name arguments) => match classNamed spec spec.fuel scope name arguments with
      -- One with parameters is looked at with what they are given (X.683, 9.7).
      | .ok of => if arguments.isSome then wrongClass spec of.scope of.key of.own else []
      | .error why => if (form spec spec.fuel scope (.defined name arguments)).isOk then [] else [why]
    | .object link written => match (do objectOf spec spec.fuel scope (← classNamed spec spec.fuel scope link none) s!"{module.name}.{own.name}" written) with
      | .ok it => wrongObject spec it ++ circular it
      | .error why => [why]
    | .objectSet link written => match classNamed spec spec.fuel scope link none with
      | .ok of => match objectsOf spec spec.fuel scope of written with
        | .ok it => wrongObjects spec of it
        | .error why => [why]
      | .error why => [why]
  found.map say
where
  wrongValue (scope : Scope) (type : Ty) (written : Written) : List Fault :=
    match form spec spec.fuel scope type with
    | .error why => [why]
    | .ok inner => match valueOf spec spec.fuel scope inner written with
      | .error why => [why]
      | .ok value => match belongs spec spec.fuel [] inner value with
        | .ok true => wrongDigits spec spec.fuel scope inner written
        | .ok false => [⟨"16.2", "the value is not one of its type"⟩]
        | .error why => [why]

/-- All that is wrong with some of the modules, which are read together with the others. -/
def Spec.wrongIn (own : Spec) (names : List String) : List Fault :=
  (own.modules.filter fun module => names.contains module.name).flatMap fun module =>
    own.wrongNames module ++ wrongVersions module ++ module.assignments.flatMap fun one =>
      let found := wrongParameters one ++ wrongCircles own module one ++ if one.parameters.isSome then [] else wrongAssignment own module one
      -- One that is found on two ways is said once.
      found ++ ((wrongHidden own module one).map fun why => { why with what := s!"{module.name}.{one.name}: {why.what}" }).filter (!found.contains ·)

/-- All that is wrong with modules. -/
def Spec.wrong (own : Spec) : List Fault :=
  own.wrongIn (own.modules.map (·.name)).eraseDups

/-- The encoding references that a module names and Annex E does not have (X.680, 12.25, sentence 4, and Annex E). They are no mistakes, for later versions of
the text can have them: whoever reads leaves out what belongs to them, and may say so (X.680, 31.3.2, note 2; 54.4, note 1; E.1, note). -/
def Module.unknownEncodings (own : Module) : List String :=
  let prefixes := own.assignments.flatMap fun one => match one.meaning with
    | .type type => (Ty.allInside one.written.length type).filterMap fun
      | .instructed reference _ _ => reference
      | _ => none
    | _ => []
  ((own.encoding :: own.sections.map (·.1)) ++ prefixes).eraseDups.filter fun name => !Gen.encodingReferences.any (·.1 == name)

end Crypto.Asn1
