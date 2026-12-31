/-!
# The objects of PDF (ISO 32000-2, 7.3)

A file consists of these, and so do the tables of the standard: the values that an entry can have and the one that it has when it is not
there are written as the objects that a file would have.
-/

namespace Pdf

/-- An object. A name is a sequence of bytes (7.3.5): here each byte is the character with its number, so that a name whose bytes are ASCII
reads as in the standard. It has no parts: two names are the same when all their bytes are (0xf96a599e). A string is a sequence of bytes,
too, and can have none (7.3.4.1: 0xa1d04bd0). The number of a real is the exact one that its digits say. There is one object `null` (7.3.9:
0x071715dc). Data of any size are a stream (7.3.8.1: 0x47ca0208, 0xb3097b52). -/
inductive Object where
  | null
  | boolean (value : Bool)
  | integer (value : Int)
  | real (value : Rat)
  | string (bytes : ByteArray)
  | name (name : String)
  | array (items : List Object)
  | dictionary (entries : List (String × Object))
  | stream (entries : List (String × Object)) (data : ByteArray)
  | reference (number generation : Nat)
deriving Inhabited

/-- The entries of a dictionary, by their keys. -/
abbrev Dictionary := List (String × Object)

namespace Object

/-- Bytes as a term of Lean, as text where they are one. -/
def bytesTerm (bytes : ByteArray) : String :=
  match String.fromUTF8? bytes with
  | some text => s!"{repr text}.toUTF8"
  | none => s!"⟨#{bytes.toList}⟩"

mutual

/-- How many objects an object is, with all that are in it. -/
def size : Object → Nat
  | .array items => sizeOfItems items + 1
  | .dictionary entries | .stream entries _ => sizeOfEntries entries + 1
  | _ => 1

def sizeOfItems : List Object → Nat
  | [] => 0
  | item :: rest => item.size + sizeOfItems rest

def sizeOfEntries : Dictionary → Nat
  | [] => 0
  | (_, value) :: rest => value.size + sizeOfEntries rest

end

mutual

/-- Whether two objects are the same one. An integer is not the same as a real with its value. -/
def same : Object → Object → Bool
  | .null, .null => true
  | .boolean a, .boolean b => a == b
  | .integer a, .integer b => a == b
  | .real a, .real b => a == b
  | .string a, .string b => a == b
  | .name a, .name b => a == b
  | .array a, .array b => sameItems a b
  | .dictionary a, .dictionary b => sameEntries a b
  | .stream a x, .stream b y => sameEntries a b && x == y
  | .reference a m, .reference b n => a == b && m == n
  | _, _ => false

def sameItems : List Object → List Object → Bool
  | [], [] => true
  | a :: s, b :: t => a.same b && sameItems s t
  | _, _ => false

def sameEntries : Dictionary → Dictionary → Bool
  | [], [] => true
  | (k, a) :: s, (l, b) :: t => k == l && a.same b && sameEntries s t
  | _, _ => false

end

mutual

theorem eq_of_same : (a b : Object) → a.same b = true → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp_all [same]
    all_goals
      first
      | exact items_eq_of_same _ _ h
      | exact entries_eq_of_same _ _ h
      | exact entries_eq_of_same _ _ h.1

theorem items_eq_of_same : (a b : List Object) → sameItems a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameItems] at h
  | _ :: _, [], h => by simp [sameItems] at h
  | a :: s, b :: t, h => by
    simp only [sameItems, Bool.and_eq_true] at h
    rw [a.eq_of_same b h.1, items_eq_of_same s t h.2]

theorem entries_eq_of_same : (a b : Dictionary) → sameEntries a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameEntries] at h
  | _ :: _, [], h => by simp [sameEntries] at h
  | (k, a) :: s, (l, b) :: t, h => by
    simp only [sameEntries, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, a.eq_of_same b h.1.2, entries_eq_of_same s t h.2]

end

mutual

theorem same_self : (a : Object) → a.same a = true
  | .null | .boolean _ | .integer _ | .real _ | .string _ | .name _ | .reference _ _ => by simp [same]
  | .array a => by simpa [same] using items_same_self a
  | .dictionary a => by simpa [same] using entries_same_self a
  | .stream a _ => by simpa [same] using entries_same_self a

theorem items_same_self : (a : List Object) → sameItems a a = true
  | [] => rfl
  | a :: s => by simp [sameItems, same_self a, items_same_self s]

theorem entries_same_self : (a : Dictionary) → sameEntries a a = true
  | [] => rfl
  | (_, a) :: s => by simp [sameEntries, same_self a, entries_same_self s]

end

instance : BEq Object := ⟨same⟩

instance : LawfulBEq Object where
  eq_of_beq := eq_of_same _ _
  rfl := same_self _

instance : DecidableEq Object := instDecidableEqOfLawfulBEq

/-- One of the kinds of objects with what it has. -/
def made (kind : String) (parts : List String) : String := s!".{" ".intercalate (kind :: parts)}"

mutual

/-- An object as a term of Lean: `.name "Catalog"`. -/
def term : Object → String
  | .null => made "null" []
  | .boolean value => made "boolean" [toString value]
  | .integer value => made "integer" [if value < 0 then s!"({value})" else s!"{value}"]
  | .real value => made "real" [s!"({repr value})"]
  | .string bytes => made "string" [bytesTerm bytes]
  | .name text => made "name" [reprStr text]
  | .array items => made "array" [s!"[{", ".intercalate (itemTerms items)}]"]
  | .dictionary entries => made "dictionary" [s!"[{", ".intercalate (entryTerms entries)}]"]
  | .stream entries data => made "stream" [s!"[{", ".intercalate (entryTerms entries)}]", s!"({bytesTerm data})"]
  | .reference number generation => made "reference" [toString number, toString generation]

def itemTerms : List Object → List String
  | [] => []
  | item :: rest => item.term :: itemTerms rest

def entryTerms : Dictionary → List String
  | [] => []
  | (key, value) :: rest => s!"({repr key}, {value.term})" :: entryTerms rest

end

instance : Repr Object := ⟨fun object _ => object.term⟩

/-- The number that an integer or a real is (7.3.3). -/
def number? : Object → Option Rat
  | .integer n => some n
  | .real x => some x
  | _ => none

/-- The number that an integer is where it is not below 0: an index, a count, or bits. Another one names nothing, and not the first of what there is. -/
def natural? : Object → Option Nat
  | .integer n => if 0 ≤ n then some n.toNat else none
  | _ => none

/-- The bits that an integer has as a word of flags: the lowest 32 of its two's complement, also where it is below 0 (7.6.4.2, 0x5d86a5d0). -/
def flags? : Object → Option Nat
  | .integer n => some (n % 2 ^ 32).toNat
  | _ => none

/-- The number and the generation that a reference has (7.3.10). -/
def reference? : Object → Option (Nat × Nat)
  | .reference number generation => some (number, generation)
  | _ => none

/-- The entries of a dictionary, or of the one that a stream begins with (7.3.8.1). -/
def entries : Object → Dictionary
  | .dictionary entries | .stream entries _ => entries
  | _ => []

/-- The objects that stand in an object itself: those of an array, and the values of a dictionary. A walk over an object with all that is in it goes
on with these, and has less before it each time. -/
def parts : Object → List Object
  | .array items => items
  | object => object.entries.map (·.2)

theorem sizeOfItems_append (first second : List Object) : sizeOfItems (first ++ second) = sizeOfItems first + sizeOfItems second := by
  induction first with
  | nil => simp [sizeOfItems]
  | cons one rest again => simp only [List.cons_append, sizeOfItems, again]; omega

theorem sizeOfItems_values (entries : Dictionary) : sizeOfItems (entries.map (·.2)) = sizeOfEntries entries := by
  induction entries with
  | nil => rfl
  | cons one rest again => simp only [List.map_cons, sizeOfItems, sizeOfEntries, again]

theorem size_of_parts (object : Object) : object.size = sizeOfItems object.parts + 1 := by
  cases object <;> simp [size, parts, entries, sizeOfItems_values, sizeOfItems]

theorem size_of_lookup {entries : Dictionary} {key : String} {value : Object} (is : entries.lookup key = some value) :
    value.size ≤ sizeOfEntries entries := by
  induction entries with
  | nil => simp at is
  | cons one rest again =>
    obtain ⟨own, object⟩ := one
    rw [List.lookup_cons] at is
    rw [sizeOfEntries]
    split at is
    · cases is; omega
    · have := again is; omega

end Object

end Pdf
