import Crypto.Asn1.Notation

/-!
# What modules say, without their notation

Modules, assignments, types, constraints and classes as data, and how they are read from the trees of ASN.1's grammar. Some notation can only be
read when it is known what governs it: a value, the setting of a field, an object, an actual parameter (X.680, 17.7; X.681, 11.7; X.683,
9.6). That stays a list of items here, and is read as the production that its governor asks for when the governor is known.

A comment names a sentence of the texts by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-- Items that are read when it is known what governs them. -/
abbrev Written := List Token

/-! ## Trees -/

def Tree.name : Tree → String
  | .node name _ _ => name
  | .item _ => ""

def Tree.alternative : Tree → Nat
  | .node _ i _ => i
  | .item _ => 0

def Tree.parts : Tree → List Tree
  | .node _ _ parts => parts
  | .item _ => []

/-- The first part of this name. -/
def Tree.part? (own : Tree) (name : String) : Option Tree :=
  own.parts.find? (·.name == name)

/-- What has lists of its own: the members of a list are not looked for in there. -/
def ownLists : List String := ["Type", "Value", "Constraint", "ValueSet", "ObjectSet", "Object"]

mutual
/-- The nodes of this name in a tree, without those inside of them: the members of a list, however its production repeats itself. A type in it
has its own members (`ownLists`). -/
def Tree.all (name : String) : Tree → List Tree
  | .item _ => []
  | .node own i parts => if own == name then [.node own i parts] else if ownLists.contains own then [] else Tree.allOf name parts

def Tree.allOf (name : String) : List Tree → List Tree
  | [] => []
  | tree :: more => tree.all name ++ Tree.allOf name more
end

/-- The characters of the first item. -/
def Tree.text (own : Tree) : String :=
  match own.tokens.head? with
  | some token => match token.item with
    | .name text | .field text | .number text | .real text | .bits text | .hex text | .quoted text | .sign text | .xml text => text
  | none => ""

/-! ## Names and tags -/

/-- A name of something, with its module where it is said: an external reference (X.680, 3.8.42, 14.6 and 14.7; X.681, 8.3). -/
structure Ref where
  module : Option String := none
  name : String
deriving Repr, DecidableEq, Inhabited

/-- The classes of tags (X.680, 8.1, sentence 2), in their canonical order (X.680, 8.6 a). -/
inductive TagClass where
  | «universal» | application | context | «private»
deriving Repr, DecidableEq, Inhabited

/-- A tag: a class and a number in it (X.680, 3.8.77, 8.1 and 8.2). -/
structure Tag where
  «class» : TagClass
  number : Nat
deriving Repr, DecidableEq, Inhabited

def TagClass.order : TagClass → Nat
  | .universal => 0
  | .application => 1
  | .context => 2
  | .private => 3

/-- The canonical order of tags: by their classes, and in a class by their numbers (X.680, 8.5 and 8.6). -/
def Tag.isBefore (a b : Tag) : Bool :=
  a.class.order < b.class.order || a.class == b.class && a.number < b.number

/-- What a module says of tags without `IMPLICIT` or `EXPLICIT`: explicit when it says nothing (X.680, 13.2 and 13.3). -/
inductive TagDefault where
  | explicit | implicit | automatic
deriving Repr, DecidableEq, Inhabited

/-- How a tag is put on a type: with the type's own beside it, or in its place (X.680, 31.2.6). -/
inductive Tagging where
  | explicit | implicit
deriving Repr, DecidableEq, Inhabited

/-! ## Types -/

mutual
/-- A type as it is written (X.680, 17.1 to 17.5). Its values are what `Net` of the texts call abstract values (X.680, 3.8.2 and 3.8.86). -/
inductive Ty where
  /-- BOOLEAN: two values (X.680, 3.8.8 and 18.1). -/
  | boolean
  /-- INTEGER: the whole numbers; names of some of them are only for its notation (X.680, 3.8.48, 19.1 and 19.3). -/
  | integer (named : List (String × Written))
  /-- ENUMERATED: values that have a name each, with the number that some of them say (X.680, 3.8.30 and 20.1). `more` are those behind an
  extension marker. -/
  | enumerated (root : List (String × Option Written)) (more : Option (List (String × Option Written))) (exception : Option Written := none)
  /-- REAL (X.680, 3.8.60 and 21.1). -/
  | real
  /-- BIT STRING, with names for some bits (X.680, 3.8.7 and 22.1). -/
  | bitString (named : List (String × Written))
  /-- OCTET STRING (X.680, 3.8.55 and 23.1). -/
  | octetString
  /-- NULL: one value (X.680, 3.8.51 and 24.1). -/
  | null
  /-- SEQUENCE: a value for each of its components, in their order (X.680, 3.8.67 and 25.1). -/
  | sequence (own : Lists)
  /-- SET: the same without an order (X.680, 3.8.72 and 27.1). -/
  | set (own : Lists)
  /-- SEQUENCE OF: any number of values of one type, in an order (X.680, 3.8.68 and 26.1). -/
  | sequenceOf (name : Option String) (of : Ty)
  /-- SET OF: the same without an order (X.680, 3.8.73 and 28.1). -/
  | setOf (name : Option String) (of : Ty)
  /-- CHOICE: a value of one of its types (X.680, 3.8.14 and 29.1). -/
  | choice (own : Lists)
  /-- The type of one alternative of a choice (X.680, 3.8.66 and 30.1). -/
  | selection (name : String) (of : Ty)
  /-- A type with another tag (X.680, 3.8.78, 3.8.79 and 31.2.1). `isNamed` says that `TAG:` stands before it. -/
  | tagged (isNamed : Bool) (tagClass : Option TagClass) (number : Written) (how : Option Tagging) (of : Ty)
  /-- A type with an instruction for some encoding rules (X.680, 3.8.27, 3.8.87, 9.1, 9.4 and 31.3.1). -/
  | instructed (reference : Option String) (instruction : Written) (of : Ty)
  | objectIdentifier | relativeOid | iri | relativeIri
  | embeddedPdv | external
  | time | date | timeOfDay | dateTime | duration
  /-- A type of strings over characters that its name says (X.680, 3.8.12, 3.8.65 and 41). -/
  | string (name : String)
  /-- CHARACTER STRING (X.680, 3.8.89 and 44.1). -/
  | characterString
  /-- GeneralizedTime, UTCTime or ObjectDescriptor (X.680, 45.1). -/
  | useful (name : String)
  /-- A name of a type, with what it is given if it has parameters (X.680, 14.1; X.683, 9.2). -/
  | defined (name : Ref) (arguments : Option (List Written))
  /-- What stands in a field of a class, an object or a set of objects (X.680, 17.3; X.681, 14.1 and 15.1). -/
  | field (of : Ref) (arguments : Option (List Written)) (path : List String)
  /-- INSTANCE OF a class (X.681, C.2). -/
  | instanceOf (name : Ref)
  /-- ANY, with the component that says which type it is: X.680 has it no more, and some RFCs still do (`old`). -/
  | any (definedBy : Option String)
  /-- A type with a constraint, its parent (X.680, 3.8.16, 3.8.58, 3.8.76 and 49.1). -/
  | constrained (of : Ty) (by_ : Constraint)

/-- The components of a sequence or set, or the alternatives of a choice: those before an extension marker, those that were added, and those
behind a second marker (X.680, 25.1 and 29.1; 3.8.31, 3.8.35 to 3.8.37 and 3.8.39 to 3.8.41). -/
inductive Lists where
  | mk (first : List Part) (more : Option (List Part)) (last : Option (List Part)) (exception : Option Written)

/-- A component or an alternative (X.680, 3.8.15 and 17.5). -/
inductive Part where
  | one (name : String) (type : Ty) (presence : Presence)
  /-- COMPONENTS OF another type (X.680, 25.5 and 27.2). -/
  | componentsOf (type : Ty)
  /-- What one version added together, between version brackets (X.680, 3.8.32, 3.8.95 and 3.8.96). -/
  | group (version : Option Nat) (parts : List Part)

/-- Whether a component has to have a value (X.680, 25.11 and 25.12). -/
inductive Presence where
  | required
  | optional
  | default (value : Written)

/-- A constraint, and the exception identifier behind it (X.680, 49.6 and 53.2). -/
inductive Constraint where
  | mk (spec : ConstraintSpec) (exception : Option Written)

/-- What a constraint says (X.680, 49.6 and 49.7; X.682, 8.1 and 8.2). -/
inductive ConstraintSpec where
  /-- A set of values: `ElementSetSpecs`, with what is behind an extension marker (X.680, 50.1). -/
  | subtype (root : Elements) (more : Option (Option Elements))
  /-- CONSTRAINED BY: something that no notation says (X.682, 3.4.9 and 9.1). -/
  | user (parameters : List (Option Written × Written))
  /-- The values that a set of objects has in a column, and for which values of other components (X.682, 3.4.1, 3.4.3 and 10.7). Each of
  these is said by how many levels up it begins, none for the outermost one, and the names from there. -/
  | relation (set : Written) (at_ : List (Option Nat × List String))
  /-- What the bits or octets are an encoding of, and by which rules (X.682, 11.1; X.680, 3.8.17). -/
  | contents (type : Option Ty) (by_ : Option Written)

/-- Elements of a set: values of a type, or objects of a class (X.680, 3.8.22, 3.8.23 and 50.1 to 50.6). -/
inductive Elements where
  /-- A value, a type, an object or a set of objects: the governor says which (X.680, 51.2, 51.3 and 51.6; X.681, 12.10). -/
  | one (written : Written)
  /-- INCLUDES a type (X.680, 51.3.1). -/
  | includes (type : Ty)
  /-- From one end to another, each closed or open, or as far as the parent goes (X.680, 51.4). -/
  | range (low : Option Written) (isLowOpen : Bool) (high : Option Written) (isHighOpen : Bool)
  | size (constraint : Constraint)
  | alphabet (constraint : Constraint)
  /-- WITH COMPONENT (X.680, 51.8.4). -/
  | component (constraint : Constraint)
  /-- WITH COMPONENTS: whether it begins with `...`, and for each name what its value and its presence have to be (X.680, 51.8.5 to
  51.8.10). -/
  | components (isPartial : Bool) (own : List (String × Option Constraint × Option Demand))
  | pattern (written : Written)
  /-- SETTINGS of the properties of times (X.680, 51.10). -/
  | settings (text : String)
  | all
  | union (a b : Elements)
  | intersection (a b : Elements)
  | except (a b : Elements)

/-- What a component's presence has to be (X.680, 51.8.10). -/
inductive Demand where
  | present | absent | optional
end

/-- What a type has as its exception identifier behind its extension marker (X.680, 53.2). -/
def Ty.exception? : Ty → Option Written
  | .sequence (.mk _ _ _ exception) | .set (.mk _ _ _ exception) | .choice (.mk _ _ _ exception) | .enumerated _ _ exception => exception
  | _ => none

instance : Inhabited Ty := ⟨.null⟩
instance : Inhabited Lists := ⟨.mk [] none none none⟩
instance : Inhabited Elements := ⟨.all⟩
instance : Inhabited Constraint := ⟨.mk (.subtype .all none) none⟩

mutual
/-- All that is written in a type, for a look at the names in it. `fuel` is how deep it is. -/
def Ty.written : (fuel : Nat) → Ty → Written
  | 0, _ => []
  | fuel + 1, own => match own with
    | .integer named | .bitString named => named.flatMap (·.2)
    | .enumerated root more exception => ((root ++ more.getD []).flatMap fun one => one.2.getD []) ++ exception.getD []
    | .sequence lists | .set lists | .choice lists => let .mk first more last exception := lists
      (first ++ more.getD [] ++ last.getD []).flatMap (Part.written fuel) ++ exception.getD []
    | .sequenceOf _ of | .setOf _ of | .selection _ of => of.written fuel
    | .tagged _ _ number _ of => number ++ of.written fuel
    | .instructed _ instruction of => instruction ++ of.written fuel
    | .defined name arguments | .field name arguments _ =>
      ⟨"", name.name, .name name.name⟩ :: (arguments.getD []).flatten
    | .instanceOf name => [⟨"", name.name, .name name.name⟩]
    | .constrained of by_ => of.written fuel ++ by_.written fuel
    | _ => []

def Part.written : (fuel : Nat) → Part → Written
  | 0, _ => []
  | fuel + 1, own => match own with
    | .one _ type presence => type.written fuel ++ match presence with
      | .default value => value
      | _ => []
    | .componentsOf type => type.written fuel
    | .group _ parts => parts.flatMap (Part.written fuel)

def Constraint.written : (fuel : Nat) → Constraint → Written
  | 0, _ => []
  | fuel + 1, .mk spec _ => match spec with
    | .subtype root more => root.written fuel ++ match more with
      | some (some more) => more.written fuel
      | _ => []
    | .user all => all.flatMap fun (governor, own) => governor.getD [] ++ own
    | .relation set _ => set
    | .contents type by_ => (match type with
      | some type => type.written fuel
      | none => []) ++ by_.getD []

def Elements.written : (fuel : Nat) → Elements → Written
  | 0, _ => []
  | fuel + 1, own => match own with
    | .one own | .pattern own => own
    | .includes type => type.written fuel
    | .range low _ high _ => low.getD [] ++ high.getD []
    | .size by_ | .alphabet by_ | .component by_ => by_.written fuel
    | .components _ all => all.flatMap fun (_, by_, _) => match by_ with
      | some by_ => by_.written fuel
      | none => []
    | .union a b | .intersection a b | .except a b => a.written fuel ++ b.written fuel
    | .settings _ | .all => []
end

/-- Whether a constraint is a set of values and nothing else (X.680, 51.5.3 and 51.7.3). -/
def Constraint.isPlain : Constraint → Bool
  | .mk (.subtype _ _) _ => true
  | _ => false

mutual
/-- Whether a constraint is extensible: a marker at its outer level, or arithmetic of sets of which one is (X.680, 3.8.34 and 50.4), where an alphabet
with an extensible constraint is one (X.680, 51.7.4). A type inside is never one (X.680, 51.3.3). -/
def Constraint.isExtensible : Constraint → Bool
  | .mk (.subtype root more) _ => more.isSome || root.isExtensible
  | _ => false

def Elements.isExtensible : Elements → Bool
  -- An alphabet with an extensible constraint is one (X.680, 51.7.4), and so is a size, whose values are those of its constraint's
  -- (X.680, 51.5.3 with 50.4).
  | .alphabet by_ | .size by_ => by_.isExtensible
  | .union a b | .intersection a b => a.isExtensible || b.isExtensible
  | .except a _ => a.isExtensible
  | _ => false
end

/-! ## Classes -/

/-- Whether an object can leave a field out, and what it has then (X.681, 9.5 to 9.12). -/
inductive Given (α : Type) where
  | required
  | optional
  | default (own : α)

/-- A field of a class (X.681, 3.4.5 and 9.4). Its name is without the ampersand. -/
inductive ClassField where
  /-- It has any type (X.681, 3.4.20 and 9.5). -/
  | type (name : String) (omitted : Given Ty)
  /-- A value of this type, which can be what names the object (X.681, 3.4.8, 3.4.21 and 9.6). -/
  | value (name : String) (type : Ty) (isUnique : Bool) (omitted : Given Written)
  /-- A value of the type that another field has (X.681, 9.8). -/
  | variableValue (name : String) (path : List String) (omitted : Given Written)
  /-- Some values of this type (X.681, 3.4.22 and 9.9). -/
  | valueSet (name : String) (type : Ty) (omitted : Given Written)
  /-- Some values of the type that another field has (X.681, 9.10). -/
  | variableValueSet (name : String) (path : List String) (omitted : Given Written)
  /-- An object of a class: a link field (X.681, 3.4.11, 3.4.15 and 9.11). -/
  | object (name : String) (class_ : Ref) (omitted : Given Written)
  /-- Some objects of a class (X.681, 3.4.13 and 9.12). -/
  | objectSet (name : String) (class_ : Ref) (omitted : Given Written)

def ClassField.name : ClassField → String
  | .type name _ | .value name .. | .variableValue name .. | .valueSet name .. | .variableValueSet name .. | .object name ..
  | .objectSet name .. => name

/-- What stands in a definition of an object, by the syntax of its class (X.681, 3.4.3, 10.4 to 10.7). -/
inductive SyntaxToken where
  /-- A word or a comma that stands there as it is (X.681, 10.7). -/
  | literal (text : String)
  /-- What a field has (X.681, 10.8). -/
  | field (name : String)
  /-- All of it, or nothing (X.681, 10.10). -/
  | optional (own : List SyntaxToken)

/-- A class of objects: its fields, and how its objects are written if it says so (X.681, 3.4.10 and 9.3). -/
structure ClassDefinition where
  fields : List ClassField
  syntax_ : Option (List SyntaxToken) := none
deriving Inhabited

/-- What stands for a class (X.681, 9.2). -/
inductive ClassNotation where
  | defined (name : Ref) (arguments : Option (List Written))
  | definition (own : ClassDefinition)
deriving Inhabited

/-! ## Modules -/

/-- A parameter: what governs it, a type or a class or another parameter, and its name (X.683, 8.3). -/
structure Parameter where
  governor : Option Written
  name : String
deriving Repr, Inhabited

/-- What a name is given (X.680, 13.21; X.683, 8.1). -/
inductive Meaning where
  | type (own : Ty)
  | value (type : Ty) (own : Written)
  /-- A value in XML, with its tags (X.680, 16.2). -/
  | xmlValue (text : String)
  /-- `set` is what stands between the braces (X.680, 16.6 and 16.7). -/
  | valueSet (type : Ty) (root : Elements) (more : Option (Option Elements))
  | «class» (own : ClassNotation)
  | object (class_ : Ref) (own : Written)
  | objectSet (class_ : Ref) (own : Written)

instance : Inhabited Meaning := ⟨.xmlValue ""⟩

/-- An assignment: a name, its parameters if it has any, and what it means (X.683, 3.4.1 and 3.4.2). -/
structure Assignment where
  name : String
  parameters : Option (List Parameter) := none
  meaning : Meaning
  /-- All that is written, for one that can be read in two ways until it is known what a name in it stands for (X.683, 8.5). -/
  written : Written := []
  /-- The types in it that stand in what is read only later (`typesLater`). -/
  hidden : List Ty := []
  /-- Of one with parameters all types that need none of them. -/
  closed : List Ty := []
deriving Inhabited

/-- What takes the place of a module that is named: one with a later number, or below it (X.680, 13.16 f). -/
inductive Selection where
  | successors | descendants
deriving Repr, DecidableEq, Inhabited

/-- What a module takes from another one (X.680, 13.16). -/
structure Import where
  symbols : List String
  module : String
  identifier : Written := []
  selection : Option Selection := none
deriving Repr, Inhabited

/-- What a module gives to others: some names, or all of them (X.680, 13.13 and 13.14). -/
inductive Exports where
  | all
  | only (symbols : List String)
deriving Repr, Inhabited

/-- A module (X.680, 3.8.50 and 13.1). -/
structure Module where
  /-- The module's name (X.680, 13.6). -/
  name : String
  identifier : Written := []
  /-- The resource identifier behind the object identifier (X.680, 13.8). -/
  iri : Option String := none
  /-- Which encoding a prefix is about that names none: TAG, when the module says nothing (X.680, 3.8.20 and 13.5). -/
  encoding : String := "TAG"
  tags : TagDefault := .explicit
  /-- EXTENSIBILITY IMPLIED (X.680, 13.4). -/
  isExtensible : Bool := false
  exports : Exports := .all
  /-- None when there is no IMPORTS at all (X.680, 13.17). -/
  imports : Option (List Import) := none
  assignments : List Assignment := []
  /-- The sections for encodings, each with what stands in it (X.680, 3.8.26, 9.3 and 54.1). -/
  sections : List (String × Written) := []
deriving Inhabited

/-! ## Reading -/

/-- The reference that a tree has: a name, or a module's and a name with a point between them. -/
def refOf (own : Tree) : Ref :=
  match own.tokens with
  | module :: _ :: name :: _ => ⟨some module.text, withHyphens name.text.toList⟩
  | name :: _ => ⟨none, withHyphens name.text.toList⟩
  | [] => ⟨none, ""⟩

/-- What a parameterized reference is given (X.683, 9.5). -/
def argumentsOf (own : Tree) : Option (List Written) :=
  (own.part? "ActualParameterList").map fun list => (list.all "ActualParameter").map Tree.tokens

/-- A name of something, with its arguments. -/
def definedOf (own : Tree) : Ref × Option (List Written) :=
  match own.all "ActualParameterList" with
  | [] => (refOf own, none)
  | list :: _ =>
    let tokens := own.tokens.take (own.tokens.length - list.tokens.length)
    (refOf (.node "" 0 (tokens.map .item)), some ((list.all "ActualParameter").map Tree.tokens))

/-- The names of a path of fields (X.681, 9.14). -/
def pathOf (own : Tree) : List String :=
  own.tokens.filterMap fun token => match token.item with
    | .field name => some name
    | _ => none

/-- What is written behind an exclamation mark, if anything (X.680, 53.4). -/
def exceptionOf (own : Tree) : Option Written :=
  ((own.all "ExceptionIdentification").head?).map Tree.tokens

def namedOf (own : Tree) (list one : String) : List (String × Written) :=
  ((own.part? list).map fun list => (list.all one).map fun named =>
    (named.text, (named.tokens.drop 2).dropLast)).getD []

/-- A constraint behind a type is one of the type that it belongs to: behind `SEQUENCE OF` and `SET OF` of what stands behind the innermost
OF (X.680, 49.2), behind a selection of the choice (X.680, 49.3), and behind a prefix it is the same for the type with or without it (X.680,
49.4). -/
def constrain (own : Ty) (by_ : Constraint) : Ty :=
  match own with
  | .sequenceOf name of => .sequenceOf name (constrain of by_)
  | .setOf name of => .setOf name (constrain of by_)
  | .constrained (.sequenceOf name of) size => .constrained (.sequenceOf name (constrain of by_)) size
  | .constrained (.setOf name of) size => .constrained (.setOf name (constrain of by_)) size
  | .selection name of => .selection name (constrain of by_)
  | .tagged isNamed tagClass number how of => .tagged isNamed tagClass number how (constrain of by_)
  | .instructed reference instruction of => .instructed reference instruction (constrain of by_)
  | own => .constrained own by_

/-- What stands in the square brackets of a tag: whether `TAG:` is before it, its class and its number (X.680, 31.2.1). None when it is
something else, as an instruction for encodings. -/
def tagOf (own : Written) : Option (Bool × Option TagClass × Written) :=
  let (isNamed, own) : Bool × Written := match own with
    | name :: colon :: more => if name.item == Item.name "TAG" && colon.item == Item.sign ":" then (true, more) else (false, own)
    | _ => (false, own)
  let (tagClass, number) : Option TagClass × Written := match own with
    | token :: more => match token.item with
      | .name "UNIVERSAL" => (some TagClass.universal, more)
      | .name "APPLICATION" => (some .application, more)
      | .name "PRIVATE" => (some .private, more)
      | _ => (none, own)
    | [] => (none, [])
  if (table.parse "ClassNumber" number).isOk then some (isNamed, tagClass, number) else none

mutual
/-- A type. `fuel` is as many as there are items. -/
def typeOf (fuel : Nat) (own : Tree) : Option Ty := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let inner ← own.parts.head?
    match own.name with
    | "Type" | "BuiltinType" | "ReferencedType" | "PrefixedType" | "CharacterStringType" => typeOf fuel inner
    | "AnyType" => return .any (if own.alternative = 0 then none else own.tokens.getLast?.map (·.text))
    | "BooleanType" => return .boolean
    | "IntegerType" => return .integer (namedOf own "NamedNumberList" "NamedNumber")
    | "EnumeratedType" => do
      let all ← own.part? "Enumerations"
      let items (tree : Option Tree) : List (String × Option Written) := ((tree.map (Tree.all "EnumerationItem")).getD []).map fun item =>
        (item.text, if item.alternative = 0 then none else some ((item.tokens.drop 2).dropLast))
      return .enumerated (items (all.part? "RootEnumeration"))
        (if all.alternative = 0 then none else some (items (all.part? "AdditionalEnumeration"))) ((all.part? "ExceptionSpec").bind exceptionOf)
    | "RealType" => return .real
    | "BitStringType" => return .bitString (namedOf own "NamedBitList" "NamedBit")
    | "OctetStringType" => return .octetString
    | "NullType" => return .null
    | "SequenceType" => return .sequence (← listsOf fuel own)
    | "SetType" => return .set (← listsOf fuel own)
    | "ChoiceType" => return .choice (← listsOf fuel own)
    | "SequenceOfType" | "SetOfType" => do
      let (name, of) ← match own.part? "NamedType" with
        | some named => pure (some named.text, ← typeOf fuel (← named.part? "Type"))
        | none => pure (none, ← typeOf fuel (← own.part? "Type"))
      return if own.name == "SetOfType" then .setOf name of else .sequenceOf name of
    | "TypeWithConstraint" => do
      let (name, of) ← match own.part? "NamedType" with
        | some named => pure (some named.text, ← typeOf fuel (← named.part? "Type"))
        | none => pure (none, ← typeOf fuel (← own.part? "Type"))
      let constraint ← match own.part? "Constraint" with
        | some constraint => constraintOf fuel constraint
        | none => do
          let size ← own.part? "SizeConstraint"
          pure (.mk (.subtype (.size (← constraintOf fuel (← size.part? "Constraint"))) none) none)
      return .constrained (if own.text == "SET" then .setOf name of else .sequenceOf name of) constraint
    | "SelectionType" => return .selection own.text (← typeOf fuel (← own.part? "Type"))
    | "TaggedType" => do
      let (isNamed, tagClass, number) ← tagOf ((((own.part? "Tag").map Tree.tokens).getD []).drop 1).dropLast
      let how := if own.alternative = 0 then none else if own.alternative = 1 then some Tagging.implicit else some .explicit
      return .tagged isNamed tagClass number how (← typeOf fuel (← own.part? "Type"))
    | "EncodingPrefixedType" => do
      let before ← own.part? "EncodingPrefix"
      let of ← typeOf fuel (← own.part? "Type")
      -- What can be a tag is read as one: which of the two it is, the module says (X.680, 31.3.3, note).
      match tagOf ((before.tokens.drop 1).dropLast) with
      | some (isNamed, tagClass, number) => return .tagged isNamed tagClass number none of
      | none =>
        let reference ← before.part? "EncodingReference"
        let instruction ← before.part? "EncodingInstruction"
        return .instructed (if reference.tokens.isEmpty then none else some reference.text) instruction.tokens of
    | "ObjectIdentifierType" => return .objectIdentifier
    | "RelativeOIDType" => return .relativeOid
    | "IRIType" => return .iri
    | "RelativeIRIType" => return .relativeIri
    | "EmbeddedPDVType" => return .embeddedPdv
    | "ExternalType" => return .external
    | "TimeType" => return .time
    | "DateType" => return .date
    | "TimeOfDayType" => return .timeOfDay
    | "DateTimeType" => return .dateTime
    | "DurationType" => return .duration
    | "RestrictedCharacterStringType" => return .string own.text
    | "UnrestrictedCharacterStringType" => return .characterString
    | "UsefulType" => return .useful own.text
    | "DefinedType" => let (name, arguments) := definedOf own; return .defined name arguments
    | "ObjectClassFieldType" => return .field (refOf inner) none (pathOf own)
    | "TypeFromObject" | "ValueSetFromObjects" => let (name, arguments) := definedOf inner; return .field name arguments (pathOf own)
    | "InstanceOfType" => return .instanceOf (refOf (← own.part? "DefinedObjectClass"))
    | "ConstrainedType" => match own.part? "Constraint" with
      | some constraint => return constrain (← typeOf fuel inner) (← constraintOf fuel constraint)
      | none => typeOf fuel inner
    | _ => none

/-- The components of a type, or its alternatives. -/
def listsOf (fuel : Nat) (own : Tree) : Option Lists := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let isMarked := !(own.all "ExtensionAndException").isEmpty
    let exception := ((own.all "ExtensionAndException").head?).bind exceptionOf
    let roots := own.all "RootComponentTypeList" ++ own.all "RootAlternativeTypeList"
    let marker := (own.parts.flatMap fun tree => if tree.name == "ComponentTypeLists" then tree.parts else [tree]).findIdx
      (·.name == "ExtensionAndException")
    let parts := own.parts.flatMap fun tree => if tree.name == "ComponentTypeLists" || tree.name == "AlternativeTypeLists" then tree.parts else [tree]
    let marker := if isMarked then parts.findIdx (·.name == "ExtensionAndException") else marker
    let isRoot (tree : Tree) := tree.name == "RootComponentTypeList" || tree.name == "RootAlternativeTypeList"
    let before := (parts.take marker).filter isRoot
    let behind := (parts.drop marker).filter isRoot
    let list (trees : List Tree) : Option (List Part) := do
      let all ← trees.mapM fun tree => (tree.all "ComponentType" ++ (if tree.all "ComponentType" |>.isEmpty then tree.all "NamedType" else [])).mapM
        (partOf fuel)
      return all.flatten
    let first ← list (if isMarked then before else roots)
    if !isMarked then return .mk first none none none
    let additions := (own.all "ExtensionAddition" ++ own.all "ExtensionAdditionAlternative")
    let more ← additions.mapM fun addition => match addition.parts.head? with
      | some tree =>
        if tree.name == "ExtensionAdditionGroup" || tree.name == "ExtensionAdditionAlternativesGroup" then do
          let version := (tree.part? "VersionNumber").bind fun version => decimal? version.text
          return .group version (← list [tree])
        else partOf fuel tree
      | none => none
    -- A second marker can stand at the end, with nothing behind it.
    let isClosed := (own.all "OptionalExtensionMarker").any fun tree => !tree.tokens.isEmpty
    let last ← if behind.isEmpty then pure (if isClosed then some [] else none) else some <$> list behind
    return .mk first (some more) last exception

def partOf (fuel : Nat) (own : Tree) : Option Part := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if own.name == "NamedType" then return .one own.text (← typeOf fuel (← own.part? "Type")) .required
    match own.alternative with
    | 3 => return .componentsOf (← typeOf fuel (← own.part? "Type"))
    | i =>
      let named ← own.part? "NamedType"
      let presence := match i with
        | 0 => Presence.required
        | 1 => .optional
        | _ => .default (((own.part? "Value").map Tree.tokens).getD [])
      return .one named.text (← typeOf fuel (← named.part? "Type")) presence

def constraintOf (fuel : Nat) (own : Tree) : Option Constraint := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let spec ← own.part? "ConstraintSpec"
    let exception := (own.part? "ExceptionSpec").bind exceptionOf
    let inner ← spec.parts.head?
    let own ← if inner.name == "SubtypeConstraint" then do
        let (root, more) ← setsOf fuel (← inner.part? "ElementSetSpecs")
        pure (ConstraintSpec.subtype root more)
      else do
        let inner ← inner.parts.head?
        match inner.name with
        | "UserDefinedConstraint" => pure (.user ((inner.all "UserDefinedConstraintParameter").map fun one =>
            match one.part? "Governor" with
            | some governor => (some governor.tokens, one.tokens.drop (governor.tokens.length + 1))
            | none => (none, one.tokens)))
        | "TableConstraint" => do
          match inner.part? "ComponentRelationConstraint" with
          | some relation => pure (.relation (((relation.part? "DefinedObjectSet").map Tree.tokens).getD [])
              ((relation.all "AtNotation").map fun one =>
                (if one.alternative = 0 then none
                  else some (((one.part? "Level").map fun level => level.tokens.length).getD 0),
                 one.tokens.filterMap fun token => match token.item with
                   | .name name => some name
                   | _ => none)))
          | none => pure (.subtype (.one inner.tokens) none)
        | "ContentsConstraint" => do
          let type ← match inner.part? "Type" with
            | some type => some <$> typeOf fuel type
            | none => pure none
          pure (.contents type ((inner.part? "Value").map Tree.tokens))
        | _ => none
    return .mk own exception

/-- What is before an extension marker, and what is behind it if there is one. -/
def setsOf (fuel : Nat) (own : Tree) : Option (Elements × Option (Option Elements)) := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let root ← elementsOf fuel (← own.part? "RootElementSetSpec")
    match own.alternative with
    | 0 => return (root, none)
    | 1 => return (root, some none)
    | _ => return (root, some (some (← elementsOf fuel (← own.part? "AdditionalElementSetSpec"))))

def elementsOf (fuel : Nat) (own : Tree) : Option Elements := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let inner ← own.parts.head?
    match own.name with
    | "ElementSetSpec" =>
      if own.alternative = 0 then elementsOf fuel inner
      else return .except .all (← elementsOf fuel (← (← own.part? "Exclusions").part? "Elements"))
    | "Unions" =>
      if own.alternative = 0 then elementsOf fuel inner
      else return .union (← elementsOf fuel (← own.part? "UElems")) (← elementsOf fuel (← own.part? "Intersections"))
    | "Intersections" =>
      if own.alternative = 0 then elementsOf fuel inner
      else return .intersection (← elementsOf fuel (← own.part? "IElems")) (← elementsOf fuel (← own.part? "IntersectionElements"))
    | "IntersectionElements" =>
      if own.alternative = 0 then elementsOf fuel inner
      else return .except (← elementsOf fuel (← own.part? "Elems")) (← elementsOf fuel (← (← own.part? "Exclusions").part? "Elements"))
    | "RootElementSetSpec" | "AdditionalElementSetSpec" | "UElems" | "IElems" | "Elems" => elementsOf fuel inner
    | "Elements" => match own.alternative with
      | 0 => subtypeOf fuel inner
      | 1 => return .one own.tokens
      | _ => elementsOf fuel (← own.part? "ElementSetSpec")
    | _ => none

def subtypeOf (fuel : Nat) (own : Tree) : Option Elements := do
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let inner ← own.parts.head?
    match inner.name with
    | "SingleValue" | "TypeConstraint" => return .one inner.tokens
    | "ContainedSubtype" =>
      if (inner.part? "Includes").any fun own => !own.tokens.isEmpty then
        return .includes (← typeOf fuel (← inner.part? "Type"))
      else return .one inner.tokens
    | "ValueRange" | "DurationRange" | "TimePointRange" | "RecurrenceRange" => do
      let range ← (inner.all "ValueRange").head?
      let low ← range.part? "LowerEndpoint"
      let high ← range.part? "UpperEndpoint"
      let end_ (tree : Option Tree) : Option Written := tree.bind fun tree => (tree.part? "Value").map Tree.tokens
      return .range (end_ (low.part? "LowerEndValue")) (low.alternative = 1) (end_ (high.part? "UpperEndValue")) (high.alternative = 1)
    | "SizeConstraint" => return .size (← constraintOf fuel (← inner.part? "Constraint"))
    | "PermittedAlphabet" => return .alphabet (← constraintOf fuel (← inner.part? "Constraint"))
    | "InnerTypeConstraints" => match inner.part? "SingleTypeConstraint" with
      | some single => return .component (← constraintOf fuel (← single.part? "Constraint"))
      | none => do
        let all := inner.all "NamedConstraint"
        let own ← all.mapM fun one => do
          let value := (one.all "ValueConstraint").head?.bind (·.part? "Constraint")
          let value ← match value with
            | some value => some <$> constraintOf fuel value
            | none => pure none
          let presence := ((one.all "PresenceConstraint").head?.map Tree.text).bind fun
            | "PRESENT" => some Demand.present
            | "ABSENT" => some .absent
            | "OPTIONAL" => some .optional
            | _ => none
          return (one.text, value, presence)
        return .components (!(inner.all "PartialSpecification").isEmpty) own
    | "PatternConstraint" => return .pattern (((inner.part? "Value").map Tree.tokens).getD [])
    | "PropertySettings" => return .settings (String.ofList (simplestring ((inner.tokens.getLast?.map fun token => match token.item with
        | .quoted text => text
        | _ => "").getD "")))
    | _ => none
end

/-- How much fuel a tree needs: each step goes one production down, and no item is below more of them than there are. -/
def Tree.fuel (own : Tree) : Nat :=
  (own.tokens.length + 1) * 64

/-- A type from its items. -/
def readType (own : Written) : Option Ty := do
  let tree ← (table.parse "Type" own).toOption
  typeOf tree.fuel tree

/-- What stands in a value set, from its items with their braces (X.680, 16.7). -/
def readValueSet (own : Written) : Option (Elements × Option (Option Elements)) := do
  let tree ← (table.parse "ValueSet" own).toOption
  setsOf tree.fuel (← tree.part? "ElementSetSpecs")

mutual
def syntaxTokenOf : Tree → List SyntaxToken
  | .item _ => []
  | .node name i parts =>
    if name == "OptionalGroup" then [.optional (syntaxTokensOf parts)]
    else if name == "Literal" then [.literal (Tree.node name i parts).text]
    else if name == "PrimitiveFieldName" then [.field (Tree.node name i parts).text]
    else syntaxTokensOf parts

def syntaxTokensOf : List Tree → List SyntaxToken
  | [] => []
  | tree :: more => syntaxTokenOf tree ++ syntaxTokensOf more
end

/-- What a class says of leaving a field out. -/
def givenOf {α : Type} (own : Option Tree) (what : Tree → Option α) : Option (Given α) :=
  match own with
  | none => some .required
  | some tree => if tree.text == "OPTIONAL" then some .optional else (tree.parts.getLast?.bind what).map .default

def classFieldOf (own : Tree) : Option ClassField := do
  let inner ← own.parts.head?
  let name := inner.text
  let type? : Option Ty := (inner.part? "Type").bind fun tree => typeOf tree.fuel tree
  let path := pathOf ((inner.part? "FieldName").getD default)
  let written (tree : Tree) : Option Written := some tree.tokens
  let class_ := ((inner.part? "DefinedObjectClass").map refOf).getD default
  match inner.name with
  | "TypeFieldSpec" => return .type name (← givenOf ((inner.all "TypeOptionalitySpec").head?) fun tree => typeOf tree.fuel tree)
  | "FixedTypeValueFieldSpec" =>
    let isUnique := inner.tokens.any (·.item == .name "UNIQUE")
    return .value name (← type?) isUnique (← givenOf ((inner.all "ValueOptionalitySpec").head?) written)
  | "VariableTypeValueFieldSpec" => return .variableValue name path (← givenOf ((inner.all "ValueOptionalitySpec").head?) written)
  | "FixedTypeValueSetFieldSpec" => return .valueSet name (← type?) (← givenOf ((inner.all "ValueSetOptionalitySpec").head?) written)
  | "VariableTypeValueSetFieldSpec" => return .variableValueSet name path (← givenOf ((inner.all "ValueSetOptionalitySpec").head?) written)
  | "ObjectFieldSpec" => return .object name class_ (← givenOf ((inner.all "ObjectOptionalitySpec").head?) written)
  | "ObjectSetFieldSpec" => return .objectSet name class_ (← givenOf ((inner.all "ObjectSetOptionalitySpec").head?) written)
  | _ => none

def classOf (own : Tree) : Option ClassNotation := do
  match own.part? "ObjectClassDefn" with
  | none => let (name, arguments) := definedOf own; return .defined name arguments
  | some definition =>
    let fields ← (definition.all "FieldSpec").mapM classFieldOf
    return .definition { fields, syntax_ := ((definition.all "SyntaxList").head?).map fun list => syntaxTokensOf list.parts }

/-- A class from its items. -/
def readClass (own : Written) : Option ClassNotation := do
  classOf (← (table.parse "ObjectClass" own).toOption)

def parametersOf (own : Tree) : Option (List Parameter) :=
  (own.part? "ParameterList").map fun list => (list.all "Parameter").map fun one =>
    { governor := (one.part? "ParamGovernor").map Tree.tokens, name := ((one.part? "DummyReference").map Tree.text).getD "" }

/-- What is kept as it is written until somebody knows its governor: values, objects and sets of them, what something is given, and what only a comment says. -/
def readLater : List String := ["Value", "Object", "ObjectSet", "ActualParameterList", "UserDefinedConstraint"]

mutual
/-- The outermost types in a tree that are more than a name, `isIn` what is read later, and without these names in them. What a name is given has types in it, too. -/
def Tree.typesLater (without : List String) (isIn : Bool) : Tree → List Ty
  | .item _ => []
  | .node name i parts =>
    let own : Tree := .node name i parts
    let isFree := own.tokens.all fun token => match token.item with
      | .name name => !without.contains name
      | _ => true
    let type := if name == "Type" && isIn && isFree then match typeOf own.fuel own with
        | some (.defined ..) | some (.field ..) | none => none
        | some type => some type
      else none
    match type with
    | some type => [type]
    | none => Tree.typesLaterIn without (isIn || readLater.contains name) parts

def Tree.typesLaterIn (without : List String) (isIn : Bool) : List Tree → List Ty
  | [] => []
  | tree :: more => tree.typesLater without isIn ++ Tree.typesLaterIn without isIn more
end

def assignmentOf (own : Tree) : Option Assignment := do
  let name := own.text
  let parameters := parametersOf own
  let type : Option Ty := (own.part? "Type").bind fun tree => typeOf tree.fuel tree
  let class_ := ((own.part? "DefinedObjectClass").map refOf).getD default
  let tokens (part : String) : Written := ((own.part? part).map Tree.tokens).getD []
  let meaning ← match own.name with
    | "TypeAssignment" | "ParameterizedTypeAssignment" => type.map Meaning.type
    | "ValueAssignment" | "ParameterizedValueAssignment" => type.map fun type => .value type (tokens "Value")
    | "ValueSetTypeAssignment" | "ParameterizedValueSetTypeAssignment" => do
      let (root, more) ← setsOf own.fuel (← (← own.part? "ValueSet").part? "ElementSetSpecs")
      let type ← type
      pure (Meaning.valueSet type root more)
    | "ObjectClassAssignment" | "ParameterizedObjectClassAssignment" => (own.part? "ObjectClass").bind fun tree => (classOf tree).map .class
    | "XMLValueAssignment" => some (.xmlValue ((own.tokens.getLast?.map (·.text)).getD ""))
    | "ObjectAssignment" | "ParameterizedObjectAssignment" => some (.object class_ (tokens "Object"))
    | "ObjectSetAssignment" | "ParameterizedObjectSetAssignment" => some (.objectSet class_ (tokens "ObjectSet"))
    | _ => none
  let closed := match parameters with
    | none => []
    | some all => own.typesLater (all.map (·.name)) true
  return { name, parameters, meaning, written := own.tokens, hidden := own.typesLater [] false, closed }

/-- A module from the tree of `ModuleDefinition`. -/
def moduleOf (own : Tree) : Option Module := do
  let head ← own.part? "ModuleIdentifier"
  let identifier := ((head.all "DefinitiveOID").head?.map Tree.tokens).getD []
  let last := head.tokens.getLast?
  let iri := last.bind fun token => match token.item with
    | .quoted text => some text
    | _ => none
  let encoding := (own.part? "EncodingReferenceDefault").map Tree.text
  let tags := match ((own.part? "TagDefault").map Tree.text).getD "" with
    | "IMPLICIT" => TagDefault.implicit
    | "AUTOMATIC" => .automatic
    | _ => .explicit
  let isExtensible := (own.part? "ExtensionDefault").any fun tree => !tree.tokens.isEmpty
  let body ← own.part? "ModuleBody"
  let symbols (tree : Tree) : List String := (tree.all "Symbol").map Tree.text
  let exports := match body.part? "Exports" with
    | some tree => if tree.alternative = 0 then Exports.only (symbols tree) else .all
    | none => .all
  let imports := (body.part? "Imports").bind fun tree => if tree.tokens.isEmpty then none
    else some ((tree.all "SymbolsFromModule").map fun one =>
      let global := (one.part? "GlobalModuleReference").getD default
      let selection := (one.tokens.getLast?.map (·.text)).bind fun
        | "SUCCESSORS" => some Selection.successors
        | "DESCENDANTS" => some .descendants
        | _ => none
      ({ symbols := symbols one, module := global.text, identifier := global.tokens.drop 1, selection } : Import))
  let assignments ← (body.all "Assignment").mapM fun one => do
    let inner ← one.parts.head?
    if inner.name == "ParameterizedAssignment" then assignmentOf (← inner.parts.head?) else assignmentOf inner
  let sections := (own.all "EncodingControlSection").map fun one =>
    (((one.tokens.drop 1).head?.map (·.text)).getD "", one.tokens.drop 2)
  return { name := head.text, identifier, iri, encoding := if encoding.getD "" == "" then "TAG" else encoding.getD "TAG", tags, isExtensible,
           exports, imports, assignments, sections }

/-- A text that is one module, with what is wrong with it if it is none. -/
def readModule (text : String) (isOld : Bool := false) : Except String Module := do
  let (tree, _) ← read "ModuleDefinition" text (if isOld then oldTable else table)
  match moduleOf tree with
  | some own => return own
  | none => throw "the module has something that no rule reads"

/-- A module that a text gives itself, from its items. -/
def givenModule (own : List Item) : Option Module := do
  moduleOf (← (readTokens "ModuleDefinition" (tokensOf own)).toOption)

end Crypto.Asn1
