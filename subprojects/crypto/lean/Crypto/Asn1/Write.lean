import Crypto.Asn1.Syntax

/-!
# Modules back in the notation

A module from what `readModule` made of it, as items: what the reader keeps of a text comes out here again, so that a comparison with the text shows what it has lost. What can be written in two ways comes out in one of them: tags that are
explicit and `EXPORTS ALL` are not said (X.680, 13.2 and 13.13), a size in front of `OF` has no parentheses around it, and the names of an import have no braces behind them (X.683, 9.1).
-/

namespace Crypto.Asn1

/-- Items that stand between two signs. -/
def between (first last : String) (own : List Item) : List Item := .sign first :: own ++ [.sign last]

/-- Lists with a sign between two of them. -/
def listed (sign : String) : List (List Item) → List Item
  | [] => []
  | [one] => one
  | one :: more => one ++ .sign sign :: listed sign more

def itemsOf (own : Written) : List Item := own.map (·.item)

/-- A reference, with its module where that is said (X.680, 14.6; X.681, 8.3). -/
def Ref.items (own : Ref) : List Item := match own.module with
  | some module => [.name module, .sign ".", .name own.name]
  | none => [.name own.name]

/-- What a reference is given (X.683, 9.5). -/
def argumentItems (own : Option (List Written)) : List Item := match own with
  | some all => between "{" "}" (listed "," (all.map itemsOf))
  | none => []

/-- A path of fields (X.681, 9.14). -/
def pathItems (own : List String) : List Item := own.flatMap fun name => [.sign ".", .field name]

/-- An exception identifier behind its exclamation mark (X.680, 53.4). -/
def exceptionItems (own : Option Written) : List Item := match own with
  | some written => .sign "!" :: itemsOf written
  | none => []

/-- The names of a list with what stands in the parentheses behind each (X.680, 19.1 and 22.1). -/
def namedItems (own : List (String × Written)) : List Item :=
  if own.isEmpty then [] else between "{" "}" (listed "," (own.map fun (name, value) => .name name :: between "(" ")" (itemsOf value)))

/-- The items of an enumeration (X.680, 20.1). -/
def enumerationItems (own : List (String × Option Written)) : List (List Item) :=
  own.map fun (name, number) => .name name :: match number with
    | some number => between "(" ")" (itemsOf number)
    | none => []

/-- A word of several words, `OBJECT IDENTIFIER`. -/
def words (own : List String) : List Item := own.map .name

mutual
/-- A type (X.680, 17.1 to 17.5). `fuel` is how deep it can be, here and below. -/
def Ty.items : (fuel : Nat) → Ty → List Item
  | 0, _ => []
  | fuel + 1, own => match own with
    | .boolean => words ["BOOLEAN"]
    | .integer named => .name "INTEGER" :: namedItems named
    | .enumerated root more exception =>
      let marked := match more with
        | none => []
        | some more => [.sign "..." :: exceptionItems exception] ++ enumerationItems more
      .name "ENUMERATED" :: between "{" "}" (listed "," (enumerationItems root ++ marked))
    | .real => words ["REAL"]
    | .bitString named => words ["BIT", "STRING"] ++ namedItems named
    | .octetString => words ["OCTET", "STRING"]
    | .null => words ["NULL"]
    | .sequence own => .name "SEQUENCE" :: between "{" "}" (own.items fuel)
    | .set own => .name "SET" :: between "{" "}" (own.items fuel)
    | .choice own => .name "CHOICE" :: between "{" "}" (own.items fuel)
    | .sequenceOf name of => words ["SEQUENCE", "OF"] ++ words name.toList ++ of.items fuel
    | .setOf name of => words ["SET", "OF"] ++ words name.toList ++ of.items fuel
    -- "TypeWithConstraint": the constraint stands in front of `OF` (X.680, 49.5), and a size there has no parentheses around it.
    | .constrained (.sequenceOf name of) by_ => .name "SEQUENCE" :: by_.sizeItems fuel ++ [.name "OF"] ++ words name.toList ++ of.items fuel
    | .constrained (.setOf name of) by_ => .name "SET" :: by_.sizeItems fuel ++ [.name "OF"] ++ words name.toList ++ of.items fuel
    | .selection name of => [.name name, .sign "<"] ++ of.items fuel
    | .tagged isNamed tagClass number how of =>
      let kind := match tagClass with
        | some .universal => ["UNIVERSAL"] | some .application => ["APPLICATION"] | some .private => ["PRIVATE"] | _ => []
      let how := match how with
        | some .implicit => ["IMPLICIT"] | some .explicit => ["EXPLICIT"] | none => []
      between "[" "]" ((if isNamed then [.name "TAG", .sign ":"] else []) ++ words kind ++ itemsOf number) ++ words how ++ of.items fuel
    | .instructed reference instruction of =>
      between "[" "]" ((reference.toList.flatMap fun name => [.name name, .sign ":"]) ++ itemsOf instruction) ++ of.items fuel
    | .objectIdentifier => words ["OBJECT", "IDENTIFIER"]
    | .relativeOid => words ["RELATIVE-OID"]
    | .iri => words ["OID-IRI"]
    | .relativeIri => words ["RELATIVE-OID-IRI"]
    | .embeddedPdv => words ["EMBEDDED", "PDV"]
    | .external => words ["EXTERNAL"]
    | .time => words ["TIME"]
    | .date => words ["DATE"]
    | .timeOfDay => words ["TIME-OF-DAY"]
    | .dateTime => words ["DATE-TIME"]
    | .duration => words ["DURATION"]
    | .string name | .useful name => words [name]
    | .characterString => words ["CHARACTER", "STRING"]
    | .defined name arguments => name.items ++ argumentItems arguments
    | .field of arguments path => of.items ++ argumentItems arguments ++ pathItems path
    | .instanceOf name => words ["INSTANCE", "OF"] ++ name.items
    | .any definedBy => .name "ANY" :: (definedBy.toList.flatMap fun name => words ["DEFINED", "BY", name])
    | .constrained of by_ => of.items fuel ++ by_.items fuel

/-- The components or alternatives between the braces (X.680, 25.1 and 29.1). -/
def Lists.items : (fuel : Nat) → Lists → List Item
  | 0, _ => []
  | fuel + 1, .mk first more last exception =>
    let parts (own : List Part) : List (List Item) := own.map (Part.items fuel)
    let marked := match more with
      | none => []
      | some more => [.sign "..." :: exceptionItems exception] ++ parts more ++ match last with
        | some last => [.sign "..."] :: parts last
        | none => []
    listed "," (parts first ++ marked)

def Part.items : (fuel : Nat) → Part → List Item
  | 0, _ => []
  | fuel + 1, own => match own with
    | .one name type presence => .name name :: type.items fuel ++ match presence with
      | .required => []
      | .optional => words ["OPTIONAL"]
      | .default value => .name "DEFAULT" :: itemsOf value
    | .componentsOf type => words ["COMPONENTS", "OF"] ++ type.items fuel
    | .group version parts => between "[[" "]]" ((version.toList.flatMap fun number => [.number (toString number), .sign ":"]) ++ listed "," (parts.map (Part.items fuel)))

/-- A constraint in its parentheses (X.680, 49.6). -/
def Constraint.items : (fuel : Nat) → Constraint → List Item
  | 0, _ => []
  | fuel + 1, own => between "(" ")" (own.inner fuel)

/-- A constraint in front of `OF`: a size alone, or one in parentheses (X.680, 49.5). -/
def Constraint.sizeItems : (fuel : Nat) → Constraint → List Item
  | 0, _ => []
  | fuel + 1, own => match own with
    | .mk (.subtype (.size by_) none) none => .name "SIZE" :: by_.items fuel
    | own => own.items fuel

def Constraint.inner : (fuel : Nat) → Constraint → List Item
  | 0, _ => []
  | fuel + 1, .mk spec exception => (match spec with
    | .subtype root more => root.items fuel 0 ++ match more with
      | none => []
      | some none => [.sign ",", .sign "..."]
      | some (some more) => [.sign ",", .sign "...", .sign ","] ++ more.items fuel 0
    | .user all => words ["CONSTRAINED", "BY"] ++ between "{" "}" (listed "," (all.map fun (governor, own) => match governor with
        | some governor => itemsOf governor ++ .sign ":" :: itemsOf own
        | none => itemsOf own))
    | .relation set at_ => between "{" "}" (itemsOf set) ++ between "{" "}" (listed "," (at_.map fun (level, names) =>
        .sign "@" :: List.replicate (level.elim 0 (· + 1)) (.sign ".") ++ listed "." (names.map fun name => [.name name])))
    | .contents type by_ => (match type with
        | some type => .name "CONTAINING" :: type.items fuel
        | none => []) ++ match by_ with
        | some by_ => words ["ENCODED", "BY"] ++ itemsOf by_
        | none => []) ++ exceptionItems exception

/-- Elements of a set (X.680, 50.1). `depth` says between what they stand: 0 for a union, 1 for one of its parts, 2 for a part of an intersection, and 3 for what `EXCEPT` stands beside; one that binds less needs parentheses there. -/
def Elements.items : (fuel : Nat) → Elements → (depth : Nat) → List Item
  | 0, _, _ => []
  | fuel + 1, own, depth =>
    let inside (most : Nat) (items : List Item) : List Item := if most < depth then between "(" ")" items else items
    match own with
    | .one written => itemsOf written
    | .includes type => .name "INCLUDES" :: type.items fuel
    | .range low isLowOpen high isHighOpen =>
      let low := match low with | some own => itemsOf own | none => words ["MIN"]
      let high := match high with | some own => itemsOf own | none => words ["MAX"]
      low ++ (if isLowOpen then [.sign "<"] else []) ++ [.sign ".."] ++ (if isHighOpen then [.sign "<"] else []) ++ high
    | .size by_ => .name "SIZE" :: by_.items fuel
    | .alphabet by_ => .name "FROM" :: by_.items fuel
    | .component by_ => words ["WITH", "COMPONENT"] ++ by_.items fuel
    | .components isPartial own =>
      let one : String × Option Constraint × Option Demand → List Item := fun (name, by_, demand) =>
        .name name :: (match by_ with | some by_ => by_.items fuel | none => []) ++ match demand with
          | some .present => words ["PRESENT"] | some .absent => words ["ABSENT"] | some .optional => words ["OPTIONAL"] | none => []
      words ["WITH", "COMPONENTS"] ++ between "{" "}" (listed "," ((if isPartial then [[.sign "..."]] else []) ++ own.map one))
    | .pattern written => .name "PATTERN" :: itemsOf written
    | .settings text => [.name "SETTINGS", .quoted text]
    | .all => []
    | .union a b => inside 0 (a.items fuel 0 ++ .sign "|" :: b.items fuel 1)
    | .intersection a b => inside 1 (a.items fuel 1 ++ .sign "^" :: b.items fuel 2)
    | .except .all b => inside 0 (words ["ALL", "EXCEPT"] ++ b.items fuel 3)
    | .except a b => inside 2 (a.items fuel 3 ++ .name "EXCEPT" :: b.items fuel 3)
end

/-- What a class says of leaving a field out (X.681, 9.5). -/
def givenItems {α : Type} (write : α → List Item) : Given α → List Item
  | .required => []
  | .optional => words ["OPTIONAL"]
  | .default own => .name "DEFAULT" :: write own

/-- A field of a class (X.681, 9.4). -/
def ClassField.items (fuel : Nat) : ClassField → List Item
  | .type name given => .field name :: givenItems (Ty.items fuel) given
  | .value name of isUnique given => .field name :: of.items fuel ++ (if isUnique then words ["UNIQUE"] else []) ++ givenItems itemsOf given
  | .variableValue name path given | .variableValueSet name path given => .field name :: (pathItems path).drop 1 ++ givenItems itemsOf given
  | .valueSet name of given => .field name :: of.items fuel ++ givenItems itemsOf given
  | .object name class_ given | .objectSet name class_ given => .field name :: class_.items ++ givenItems itemsOf given

mutual
/-- The syntax of the objects of a class (X.681, 10.4 to 10.7). -/
def SyntaxToken.items : SyntaxToken → List Item
  | .literal "," => [.sign ","]
  | .literal text => [.name text]
  | .field name => [.field name]
  | .optional own => between "[" "]" (syntaxItems own)

def syntaxItems : List SyntaxToken → List Item
  | [] => []
  | own :: more => own.items ++ syntaxItems more
end

/-- A class (X.681, 9.2 and 9.3). -/
def ClassNotation.items (fuel : Nat) : ClassNotation → List Item
  | .defined name arguments => name.items ++ argumentItems arguments
  | .definition own => .name "CLASS" :: between "{" "}" (listed "," (own.fields.map (·.items fuel))) ++ match own.syntax_ with
    | some all => words ["WITH", "SYNTAX"] ++ between "{" "}" (syntaxItems all)
    | none => []

/-- An assignment (X.680, 16.1 to 16.7; X.681, 9.1, 11.1 and 12.1; X.683, 8.2). -/
def Assignment.items (own : Assignment) : List Item :=
  let fuel := own.written.length + 8
  let parameters := match own.parameters with
    | none => []
    | some all => between "{" "}" (listed "," (all.map fun one => (match one.governor with
        | some governor => itemsOf governor ++ [.sign ":"]
        | none => []) ++ [.name one.name]))
  let assign (governor meaning : List Item) : List Item := .name own.name :: parameters ++ governor ++ .sign "::=" :: meaning
  match own.meaning with
  | .type type => assign [] (type.items fuel)
  | .value type value => assign (type.items fuel) (itemsOf value)
  | .xmlValue text => assign [] [.xml text]
  | .valueSet type root more => assign (type.items fuel) (between "{" "}" ((Constraint.mk (.subtype root more) none).inner fuel))
  | .class class_ => assign [] (class_.items fuel)
  | .object class_ value | .objectSet class_ value => assign class_.items (itemsOf value)

/-- What a module takes from another one (X.680, 13.16). -/
def Import.items (own : Import) : List Item :=
  listed "," (own.symbols.map fun name => [.name name]) ++ [.name "FROM", .name own.module] ++ itemsOf own.identifier ++ match own.selection with
    | some .successors => words ["WITH", "SUCCESSORS"] | some .descendants => words ["WITH", "DESCENDANTS"] | none => []

/-- A module (X.680, 13.1), without its sections for encodings, and with what it exports only if it says that these are some. -/
def Module.items (own : Module) : List Item :=
  let tags := match own.tags with
    | .explicit => [] | .implicit => ["IMPLICIT", "TAGS"] | .automatic => ["AUTOMATIC", "TAGS"]
  let iri := own.iri.toList.map .quoted
  let exports := match own.exports with
    | .all => []
    | .only names => .name "EXPORTS" :: listed "," (names.map fun name => [.name name]) ++ [.sign ";"]
  let imports := match own.imports with
    | none => []
    | some all => .name "IMPORTS" :: all.flatMap Import.items ++ [.sign ";"]
  .name own.name :: itemsOf own.identifier ++ iri ++ [.name "DEFINITIONS"] ++ words tags ++ (if own.isExtensible then words ["EXTENSIBILITY", "IMPLIED"] else [])
    ++ [.sign "::=", .name "BEGIN"] ++ exports ++ imports ++ own.assignments.flatMap Assignment.items ++ [.name "END"]

end Crypto.Asn1
