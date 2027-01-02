import Unicode.Gen.Database

/-!
# Properties as values

A property with its names, its values and the function that gives them, so that a program can find it by a name that it reads
(spec 061 FR12). `Unicode.Gen.Properties` has all of them.
-/

namespace Unicode

/-- A value of any property. [Unicode Standard: 3.5.2/prose-1] -/
inductive PropertyValue where
  /-- Whether a code point has a binary property. -/
  | binary (b : Bool)
  /-- One of the property's named values, by its place in the list of them. -/
  | named (place : Nat)
  /-- Some of them: Script_Extensions. -/
  | set (places : List Nat)
  /-- A number, if there is one. -/
  | number (n : Option Rat)
  /-- Code points, if there is such a mapping. That of Case_Folding is always there, and can be the code point itself. -/
  | points (text : Option (List Nat))
deriving DecidableEq

/-- A property of the Character Database. [Unicode Standard: 3.5.1/prose-1, prose-10] -/
structure Property where
  /-- The short name, the long one and the others (`PropertyAliases.txt`). -/
  names : List String
  /-- The names of each of its values, by their places, for a property that has named ones (`PropertyValueAliases.txt`). Those of
  a binary one are no and yes. A place without a value has no names. -/
  values : List (List String) := []
  /-- The value of a code point in a version. -/
  value : Database → Nat → PropertyValue

/-- The values of a binary property have four names each (UAX #44 §5.8.2, table 18). -/
instance : Named Bool := ⟨[(false, ["N", "No", "F", "False"]), (true, ["Y", "Yes", "T", "True"])]⟩

namespace Property

/-- A property that is there or not, with the four names that each of the two values has. [Unicode Standard: 3.5.4/prose-4] -/
def ofBinary (names : List String) (is : Database → Nat → Bool) : Property :=
  { names, values := (Named.all (α := Bool)).map (·.2), value := fun db c => .binary (is db c) }

/-- `place` is where a value is in the list of all: its number as a constructor. A value of the type that this property never has
is one of `without`, and has no names. [Unicode Standard: 3.5.4/prose-1] -/
def ofNamed {α : Type} [Named α] (names : List String) (place : α → Nat) (value : Database → Nat → α) (without : List α := []) :
    Property :=
  { names
    values := (Named.all (α := α)).map fun (a, names) => if without.any (place · == place a) then [] else names
    value := fun db c => .named (place (value db c)) }

/-- A property whose values are numbers with names. The place of a value is the number. -/
def ofNumbered (names : List String) (named : List (Nat × List String)) (value : Database → Nat → Nat) : Property :=
  { names
    values := (List.range (named.foldl (fun most (n, _) => max most (n + 1)) 0)).map fun n => (named.lookup n).getD []
    value := fun db c => .named (value db c) }

/-- A property whose value is a set of scripts, which has no name of its own. [UAX #24: 3/prose-2/1; UAX #44: 5.7.6/requirement-1/2] -/
def ofScripts (names : List String) (value : Database → Nat → List Script) : Property :=
  { names, values := (Named.all (α := Script)).map (·.2), value := fun db c => .set ((value db c).map Script.ctorIdx) }

/-- A property whose value is a number, or nothing (`NaN`). [Unicode Standard: 3.5.4/prose-7] -/
def ofNumber (names : List String) (value : Database → Nat → Option Rat) : Property :=
  { names, value := fun db c => .number (value db c) }

/-- A mapping that every code point has. [Unicode Standard: 3.5.4/prose-9] -/
def ofMapping (names : List String) (value : Database → Nat → List Nat) : Property :=
  { names, value := fun db c => .points (some (value db c)) }

/-- A mapping that only some code points have. -/
def ofPairs (names : List String) (value : Database → Nat → Option (List Nat)) : Property :=
  { names, value := fun db c => .points (value db c) }

end Property

end Unicode
