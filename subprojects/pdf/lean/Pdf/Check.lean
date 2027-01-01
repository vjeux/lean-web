import Pdf.ObjectOrder
import Pdf.Table
import Std.Data.TreeMap

/-!
# Reading a dictionary by its table

`Table.get` gives the value of an entry, or the one that holds when it is not there, and `Table.check` says what a dictionary has that its
table refuses. What a viewer does then is its own: the standard says nothing of it.

Some of what the tables ask is not in the dictionary: whether the document is encrypted, or whether a node is the root of its tree. Who
reads the file says what is so (`Place.isSo`). Where nobody has said it, the answer is `none` and nothing is refused.
-/

namespace Pdf

/-- The objects of a file, by their numbers and generations (7.3.10, 0x55de1bb2). -/
abbrev Objects := Std.TreeMap (Nat × Nat) Object (compareLex (compareOn Prod.fst) (compareOn Prod.snd))

/-- A map gets smaller when something is taken out of it that is there: so whoever does that at each step comes to an end. -/
theorem size_erase_lt {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] {left : Std.TreeMap α β cmp} {key : α} (is : left.contains key = true) :
    (left.erase key).size < left.size := by
  have some : 0 < left.size := by
    rcases Nat.eq_zero_or_pos left.size with none | some
    · have empty : left.isEmpty = true := by rw [Std.TreeMap.isEmpty_eq_size_eq_zero]; simp [none]
      rw [Std.TreeMap.contains_of_isEmpty empty] at is
      contradiction
    · exact some
  rw [Std.TreeMap.size_erase, ite_eq_left is]
  omega

/-- Objects by their numbers, all of the generation 0. -/
def Objects.of (objects : List (Nat × Object)) : Objects :=
  Std.TreeMap.ofList (objects.map fun (number, object) => ((number, 0), object)) _

/-- What is around a dictionary. -/
structure Place where
  /-- The version of its file. -/
  version : Version
  objects : Objects := {}
  /-- The dictionaries that it is below in a tree, the nearest first. Where nobody says them, they are those that `Parent` leads to, as for
  pages and fields. The attributes of a structure element have no `Parent` (14.8.5.3), and above a field without one is the form, whose `DA`
  and `Q` hold for every field (table 224). -/
  above : Option (List Dictionary) := none
  isSo : Fact → Option Bool := fun _ => none

/-- The object that is meant: what a reference leads to, and otherwise the object itself. It is null where the file has no such object
(7.3.10, 0x324b6210). An object can be nothing but another reference (0x84a4d0fa); where such references lead in a circle there is no object
either. Outside of a content stream one object leads to another by such a reference, never by the name of a resource (7.8.3, 0x95128354). -/
def Place.follow (place : Place) (object : Object) : Object :=
  go place.objects.size object
where
  /-- After as many references as there are objects, the next leads to one that was there before. -/
  go : Nat → Object → Object
    | more + 1, .reference number generation => go more (place.objects.getD (number, generation) .null)
    | 0, .reference .. => .null
    | _, object => object

/-- The number and the generation of the object that is meant, where a reference leads to it: with two references to one object, or one to
an object that is nothing but another reference (0x84a4d0fa), it is the same. -/
def Place.identifier? (place : Place) (object : Object) : Option (Nat × Nat) :=
  go place.objects.size object none
where
  go : Nat → Object → Option (Nat × Nat) → Option (Nat × Nat)
    | more + 1, .reference number generation, _ =>
      go more (place.objects.getD (number, generation) .null) (some (number, generation))
    | _, _, last => last

/-- The dictionaries that `Parent` leads to, from each to the next (7.7.3.4, 0x3ddecf53). Nothing limits how many there are (12.7.4.1,
0x7195644d): each is an object of the file, so there can be more of them than objects only where they lead in a circle, and there it
ends. -/
def Place.parents (place : Place) (dictionary : Dictionary) : List Dictionary :=
  go place.objects.size dictionary
where
  go : Nat → Dictionary → List Dictionary
    | 0, _ => []
    | more + 1, dictionary =>
      match (dictionary.lookup "Parent").map place.follow with
      | some (.dictionary parent) => parent :: go more parent
      | _ => []

/-- The dictionaries that a dictionary is below, the nearest first. -/
def Place.ancestors (place : Place) (dictionary : Dictionary) : List Dictionary :=
  place.above.getD (place.parents dictionary)

/-- The value that a dictionary has for a key, as it stands there. Null is none, and neither is a reference that leads to null (7.3.7,
0xb83fbf01; 7.3.9, 0x9e8ae816 and 0x08d1ccc6). -/
def Place.find? (place : Place) (dictionary : Dictionary) (key : String) : Option Object :=
  (dictionary.lookup key).filter fun object => !(place.follow object matches .null)

/-- Whether an object is of a type. A real is none of `integer`, whatever its value is (7.3.3: 0xb28c5594). What the characters of a string
have to be is no matter of its type. A string of bytes can have any (7.9.2.4, 0xc93eb9be). -/
def Kind.has (place : Place) : Kind → Object → Bool
  | .reference, object => (object matches .reference ..)
  | .any, _ | .undefined, _ => true
  | .arrayOf kind, object =>
    match place.follow object with
    | .array items => items.all (kind.has place)
    | _ => false
  | kind, object =>
    match kind, place.follow object with
    | .boolean, .boolean _ | .integer, .integer _ | .number, .integer _ | .number, .real _ | .name, .name _ => true
    | .string, .string _ | .textString, .string _ | .asciiString, .string _ | .byteString, .string _ => true
    | .pdfDocString, .string _ | .date, .string _ => true
    | .array, .array _ | .dictionary, .dictionary _ | .stream, .stream .. | .textStream, .stream .. => true
    | .rectangle, .array items => items.length == 4 && items.all fun item => (place.follow item).number?.isSome
    | .nameTree, .dictionary _ | .numberTree, .dictionary _ => true
    | .function, .dictionary _ | .function, .stream .. => true
    | .fileSpecification, .string _ | .fileSpecification, .dictionary _ => true
    | _, _ => false

mutual

/-- Whether an object is the value that a text means. Where it writes `1`, a file can have `1.0`, and a reference to it in an array. -/
def Object.isValue (place : Place) (object : Object) : Object → Bool
  | .array values =>
    match object with
    | .array items => areValues place items values
    | _ => false
  | value =>
    match object.number?, value.number? with
    | some a, some b => a == b
    | _, _ => object == value

def Object.areValues (place : Place) : List Object → List Object → Bool
  | [], [] => true
  | item :: items, value :: values => (place.follow item).isValue place value && areValues place items values
  | _, _ => false

end

/-- Whether two objects are of the same type (7.3); an integer and a real are both numbers. -/
def Object.isLike : Object → Object → Bool
  | .null, .null | .boolean _, .boolean _ | .string _, .string _ | .name _, .name _ | .array _, .array _ => true
  | .dictionary _, .dictionary _ | .stream .., .stream .. | .reference .., .reference .. => true
  | a, b => a.number?.isSome && b.number?.isSome

namespace Entry

/-- The value that a dictionary has itself for the key; for one with two spellings, of the first that is there. -/
def own? (entry : Entry) (place : Place) (dictionary : Dictionary) : Option Object :=
  entry.key.names.findSome? (place.find? dictionary)

/-- Whether the entry holds for what is below its dictionary too. -/
def isInheritable (entry : Entry) (place : Place) : Bool :=
  entry.needs.any fun
    | .inheritable => true
    | .inheritableIf fact => place.isSo fact == some true
    | _ => false

/-- The value that holds for a dictionary: its own, and where it has none that of the nearest one above, when the entry is inheritable
(7.7.3.4, 0xdb9e3faf and 0x5f20ab43; 12.7.4.1, 0x58265594 and 0x5618191a; 14.8.5.3, 0xc8264d17). It is inherited as it is (0x0f789832), and
the first that is there ends the search (0x3c977309). -/
def find? (entry : Entry) (place : Place) (dictionary : Dictionary) : Option Object :=
  entry.own? place dictionary <|>
    if entry.isInheritable place then (place.ancestors dictionary).findSome? (entry.own? place) else none

/-- Whether the entry came with a later version than the file's. -/
def isLater (entry : Entry) (place : Place) : Bool :=
  entry.needs.any fun
    | .since version => (compare version place.version).isGT
    | _ => false

/-- Whether it stands as a reference, or not as one, where the text asks for that. -/
def isInPlace (entry : Entry) (object : Object) : Bool :=
  entry.needs.all fun
    | .indirect => (object matches .reference ..)
    | .direct => !(object matches .reference ..)
    | _ => true

/-- Whether a value is one of those that the text allows. They are the ones of their types: where the value can also be of a type that none
of them has, the text says nothing of it. In an array it is about each element, unless the values are arrays themselves. A `Type` or a
`Subtype` that is there has to be the right one, and need not be there where nothing says so (7.3.7: 0x29b9c9ce, 0x269c6279, 0x1a10485c). -/
def isAllowed (entry : Entry) (place : Place) (object : Object) : Bool :=
  !entry.isClosed ||
    match object with
    | .array items => if entry.values.any (·.object.isLike object) then is object else items.all fun item => is (place.follow item)
    | _ => is object
where
  is (object : Object) : Bool :=
    entry.values.any (object.isValue place ·.object) || !entry.values.any (·.object.isLike object)

end Entry

namespace Table

/-- What a table says of a key. -/
def entry? (table : Table) (key : String) : Option Entry :=
  table.entries.find? (·.key.names.contains key)

/-- What there is for an entry, each with its key. A row about many keys is about all that the dictionary has and no other row names. -/
def found (table : Table) (place : Place) (dictionary : Dictionary) (entry : Entry) : List (Key × Object) :=
  match entry.key with
  | .every _ =>
    dictionary.filterMap fun (key, object) =>
      if (table.entry? key).isNone && !(place.follow object matches .null) then some (.name key, object) else none
  | key => (entry.find? place dictionary).toList.map (key, ·)

/-- The value of an entry, or the one that holds when it is not there (7.7.3.4, 0x81075b32), also where the entry says nothing for this
dictionary (`Table.counts`). That can be the one of another entry, whose own holds when that is not there: no more of them than the table
has. -/
def given (table : Table) (place : Place) (dictionary : Dictionary) (entry : Entry) : Option Object :=
  follow table.entries.length entry
where
  follow : Nat → Entry → Option Object
    | 0, _ => none
    | more + 1, entry =>
      -- A table that adds entries to those of another can name one of the other's.
      let other (key : String) :=
        match table.entry? key with
        | some entry => follow more entry
        | none => (place.find? dictionary key).map place.follow
      match entry.find? place dictionary, entry.default with
      | some object, _ => some (place.follow object)
      | none, some (.value object) => some object
      | none, some (.entry key) => other key
      | none, some (.pair first key) => (other key).map fun second => .array [first, second]
      | none, _ => none

/-- What a table says of a key that is not there, for a value that stands elsewhere than in a dictionary of its own. -/
def default? (table : Table) (key : String) : Option Object :=
  match (table.entry? key).bind (·.default) with
  | some (.value object) => some object
  | _ => none

/-- The same for a key, of this table or of one that it adds to. -/
def givenFor (table : Table) (place : Place) (dictionary : Dictionary) (key : String) : Option Object :=
  match table.entry? key with
  | some entry => table.given place dictionary entry
  | none => (place.find? dictionary key).map place.follow

end Table

/-- Whether something is so, for a dictionary of a table: `none` when nobody has said it. A condition about the value of an entry is also
about the one that holds when it is not there. -/
def Condition.holds (table : Table) (place : Place) (dictionary : Dictionary) : Condition → Option Bool
  | .has key => some (place.find? dictionary key).isSome
  | .lacks key => some (place.find? dictionary key).isNone
  | .hasAny keys => some (keys.any fun key => (place.find? dictionary key).isSome)
  | .hasAll keys => some (keys.all fun key => (place.find? dictionary key).isSome)
  | .lacksAll keys => some (keys.all fun key => (place.find? dictionary key).isNone)
  | .is key values => some ((table.givenFor place dictionary key).any fun object => values.any (object.isValue place))
  | .above key number =>
    some (((table.givenFor place dictionary key).bind Object.number?).any fun value => (number : Rat) < value)
  | .hasKind key kind => some ((place.find? dictionary key).any (kind.has place))
  | .hasItem key kind =>
    match (place.find? dictionary key).map place.follow with
    | some (.array items) => some (items.any (kind.has place))
    | _ => some false
  | .from version => some (compare version place.version).isLE
  | .versions first last => some ((compare first place.version).isLE && (compare place.version last).isLE)
  | .fact .always => some true
  | .fact what => place.isSo what
  | .not condition => (condition.holds table place dictionary).map (!·)
  | .and a b =>
    match a.holds table place dictionary, b.holds table place dictionary with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or a b =>
    match a.holds table place dictionary, b.holds table place dictionary with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none

namespace Table

/-- Whether an entry says something for a dictionary. One that the text has only for some says nothing in all others, whatever stands there;
where nobody has said whether its dictionary is one of these (`Place.isSo`), it counts. -/
def counts (table : Table) (place : Place) (dictionary : Dictionary) (entry : Entry) : Bool :=
  entry.needs.all fun
    | .onlyIf condition => condition.holds table place dictionary != some false
    | _ => true

/-- The value of an entry, or the one that holds when it is not there, and nothing where the entry says nothing. -/
def get (table : Table) (place : Place) (dictionary : Dictionary) (entry : Entry) : Option Object :=
  if table.counts place dictionary entry then table.given place dictionary entry else none

/-- The same for a key, of this table or of one that it adds to. -/
def value? (table : Table) (place : Place) (dictionary : Dictionary) (key : String) : Option Object :=
  match table.entry? key with
  | some entry => table.get place dictionary entry
  | none => (place.find? dictionary key).map place.follow

end Table

/-- Whether the elements of an array are as the text says. -/
def Items.has (items : Items) (place : Place) (elements : List Object) : Bool :=
  items.kind.all (fun kind => elements.all (kind.has place)) && items.count.all (elements.length == ·)
    && elements.length % items.multipleOf == 0 && (!items.isNonEmpty || !elements.isEmpty)
    && (!items.areIndirect || elements.all (· matches .reference ..))
    && items.range.all fun (least, greatest) => elements.all fun element =>
      (place.follow element).number?.any fun number => least ≤ number && number ≤ greatest

/-- What a table refuses. -/
inductive Problem where
  /-- An entry that has to be there is not. -/
  | missing
  /-- One is there that must not be. -/
  | unwanted
  /-- It is of another type. -/
  | kind
  /-- It is none of the values that there are. -/
  | value
  /-- The elements of an array are others, or more or fewer. -/
  | items
  /-- It is a reference where the object itself has to stand, or the other way round. -/
  | place
deriving DecidableEq, Repr, Inhabited

/-- What an entry refuses of a value. -/
def Entry.problems (entry : Entry) (place : Place) (object : Object) : List Problem :=
  let value := place.follow object
  let hasItems : Bool := match value with
    | .array elements => entry.items.all (·.has place elements)
    | _ => true
  (if entry.kinds.any (·.has place object) then [] else [.kind])
    ++ (if entry.isAllowed place value then [] else [.value])
    ++ (if hasItems then [] else [.items])
    ++ (if entry.isInPlace object then [] else [.place])

namespace Table

/-- Whether an entry has to be there. One that is optional under a condition is not asked for where nobody can say that the condition does
not hold. -/
def isRequired (table : Table) (place : Place) (dictionary : Dictionary) (entry : Entry) : Bool :=
  let mayBeOptional := entry.needs.any fun
    | .optionalIf condition => condition.holds table place dictionary != some false
    | _ => false
  !entry.isLater place && !mayBeOptional && entry.needs.any fun
    | .required => true
    | .requiredIf condition => condition.holds table place dictionary == some true
    | _ => false

/-- Whether an entry is there that must not be. One that is inherited is not in the way. -/
def isUnwanted (table : Table) (place : Place) (dictionary : Dictionary) (entry : Entry) : Bool :=
  (entry.own? place dictionary).isSome && entry.needs.any fun
    | .absentIf condition => condition.holds table place dictionary == some true
    | _ => false

/-- What a table refuses of a dictionary, each with its key. -/
def check (table : Table) (place : Place) (dictionary : Dictionary) : List (Key × Problem) :=
  table.entries.flatMap fun entry =>
    let found := table.found place dictionary entry
    (if found.isEmpty && table.isRequired place dictionary entry then [(entry.key, .missing)] else [])
      ++ (if table.isUnwanted place dictionary entry then [(entry.key, .unwanted)] else [])
      ++ found.flatMap fun (key, object) => (entry.problems place object).map (key, ·)

/-- spec 070 FR3: a dictionary of which its table refuses nothing has every entry that has to be there. -/
theorem required_is_there {table : Table} {place : Place} {dictionary : Dictionary} (h : table.check place dictionary = [])
    {entry : Entry} (is_there : entry ∈ table.entries) (needed : table.isRequired place dictionary entry = true) :
    table.found place dictionary entry ≠ [] := by
  intro nothing
  have := List.flatMap_eq_nil_iff.mp h entry is_there
  simp [nothing, needed] at this

/-- spec 070 FR3: and what is there is of one of the types that the table has. -/
theorem kind_is_right {table : Table} {place : Place} {dictionary : Dictionary} (h : table.check place dictionary = [])
    {entry : Entry} (is_there : entry ∈ table.entries) {key : Key} {object : Object}
    (found : (key, object) ∈ table.found place dictionary entry) : ∃ kind ∈ entry.kinds, kind.has place object = true := by
  have := List.flatMap_eq_nil_iff.mp h entry is_there
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.map_eq_nil_iff] at this
  have none_here := this.2 (key, object) found
  by_cases right : entry.kinds.any (·.has place object)
  · simpa using right
  · simp [Entry.problems, right] at none_here

/-- spec 070 FR3: an entry with a name is there when its key has a value, of the dictionary's own or inherited. -/
theorem found_iff {table : Table} {place : Place} {dictionary : Dictionary} {entry : Entry} {key : String}
    (h : entry.key = .name key) : table.found place dictionary entry ≠ [] ↔ (entry.find? place dictionary).isSome := by
  cases found : entry.find? place dictionary <;> simp [Table.found, h, found]

end Table

end Pdf
