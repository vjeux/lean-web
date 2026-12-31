import Node.Cpp.Library
import Node.Cpp.Std.Element

/-!
# `std::basic_string_view`

[string.view]: a pointer to characters and how many there are. Here for `char` and for characters of two bytes; `unit` says how many bytes one has. The text
has two members for that, `data_` and `size_`, and says every function by them. In memory they are at 0 and at 8, 16 bytes together.
-/

namespace Node.Cpp.Std

/-- A view: where its characters are, and how many. -/
structure View where
  data : Ptr
  size : Nat
deriving DecidableEq, Repr, Inhabited

namespace View

def size_of : Nat := 16

/-- The view in the 16 bytes at a place. -/
def read (this : Ptr) : M View := return ⟨← load Ptr this, (← load UInt64 (this +ₚ 8)).toNat⟩

def write (this : Ptr) (v : View) : M Unit := do
  store this v.data
  store (this +ₚ 8) (toSize v.size)

/-- The place of a character. -/
def at_ (v : View) (unit i : Nat) : Ptr := v.data +ₚ unit * i

/-- The numbers of all characters, one after the other. -/
def units (v : View) (unit : Nat) : M (List Nat) :=
  if v.size = 0 then pure [] else do
    let bytes ← (← readBytes v.data (unit * v.size)).mapM Library.known
    return (List.range v.size).map fun i => ((List.range unit).map fun k => (bytes.getD (unit * i + k) 0).toNat * 256 ^ k).sum

/-- How many characters stand before the first one that is zero: `traits::length` ([char.traits.require]). -/
def lengthOf (unit : Nat) (p : Ptr) : M Nat := fun σ => match p with
  | .to o k => match objectOf σ o with
    | .ok b => match go b k ((b.size - k) / unit) 0 with
      | .ok n => .ok n σ
      | .error why => .error why
    | .error why => .error why
  | _ => .error (.undefined "a text at what is no object")
where
  go (b : Array Byte) (k : Nat) : (left done : Nat) → Except Stop Nat
    | 0, _ => .error (.undefined "a text without an end")
    | left + 1, done => match numberAt b k unit with
      | .ok 0 => .ok done
      | .ok _ => go b (k + unit) left (done + 1)
      | .error why => .error why

/-- What two characters say of their order: `char_traits<char>` compares them as `unsigned char` ([char.traits.specializations.char]), and the numbers here have
no sign. -/
def order : List Nat → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs => if a < b then -1 else if b < a then 1 else order as bs

/-! ## Searching ([string.view.find]) -/

/-- Whether one text begins with another. -/
def isBefore : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isBefore as bs

/-- The lowest place from `done` on at which something holds of what stands there. The end of the text is a place, too, when `hasEnd`. -/
def lowest (holds : List Nat → Bool) : List Nat → (done : Nat) → Option Nat
  | [], done => if holds [] then some done else none
  | u :: us, done => if holds (u :: us) then some done else lowest holds us (done + 1)

/-- The highest one that is at most `most`. -/
def highest (holds : List Nat → Bool) (most : Nat) : List Nat → (done : Nat) → Option Nat → Option Nat
  | [], done, last => if done ≤ most && holds [] then some done else last
  | u :: us, done, last => highest holds most us (done + 1) (if done ≤ most && holds (u :: us) then some done else last)

/-- Whether a text is not at its end, and its first character is one of some, or none of them. -/
def startsIn (all : List Nat) (isOne : Bool) : List Nat → Bool
  | [] => false
  | u :: _ => all.contains u == isOne

/-- The six functions that look for something. -/
inductive Way where
  | find | rfind | firstOf | lastOf | firstNotOf | lastNotOf

/-- [string.view.find]: the place in `all` at which `what` is found when the search begins at `from_`. -/
def search (way : Way) (all what : List Nat) (from_ : Nat) : Option Nat := match way with
  | .find => if from_ ≤ all.length then lowest (isBefore what) (all.drop from_) from_ else none
  | .rfind => highest (isBefore what) from_ all 0 none
  | .firstOf => if from_ < all.length then lowest (startsIn what true) (all.drop from_) from_ else none
  | .lastOf => highest (startsIn what true) from_ all 0 none
  | .firstNotOf => if from_ < all.length then lowest (startsIn what false) (all.drop from_) from_ else none
  | .lastNotOf => highest (startsIn what false) from_ all 0 none

/-- The place as a `size_type`, or `npos`. -/
def found (at_ : Option Nat) : UInt64 := match at_ with
  | some i => toSize i
  | none => npos

def find (way : Way) (unit : Nat) (v what : View) (from_ : UInt64) : M UInt64 := return found (search way (← v.units unit) (← what.units unit) from_.toNat)

/-- [string.view.ops], `substr`: from a place on, at most so many. -/
def substr (unit : Nat) (v : View) (pos n : UInt64) : M View :=
  if pos.toNat > v.size then thrown "std::out_of_range" else pure ⟨v.at_ unit pos.toNat, min n.toNat (v.size - pos.toNat)⟩

/-- [string.view.ops], `compare` -/
def compare (unit : Nat) (v w : View) : M Int := return order (← v.units unit) (← w.units unit)

/-- [string.view.comparison], `==`: two views of different length are not equal. -/
def equal (unit : Nat) (v w : View) : M Bool := if v.size ≠ w.size then pure false else return (← v.units unit) == (← w.units unit)

def startsWith (unit : Nat) (v w : View) : M Bool := if w.size ≤ v.size then equal unit ⟨v.data, w.size⟩ w else pure false
def endsWith (unit : Nat) (v w : View) : M Bool := if w.size ≤ v.size then equal unit ⟨v.at_ unit (v.size - w.size), w.size⟩ w else pure false

/-- The view of a text that ends with a zero. -/
def ofText (unit : Nat) (p : Ptr) : M View := return ⟨p, ← lengthOf unit p⟩

end View

end Node.Cpp.Std

/-!
## The members of the class

Each stands under its declaration in C++. An iterator of a view is a pointer to a character.
-/

namespace Node.Cpp.Std.StringView

open View (read write ofText search startsWith endsWith)

/-- `sizeof(basic_string_view)` -/
def size_of : Nat := 16

/-- A character as a view of one: how [string.view.find] and [string.view.ops] say what is done with a character. -/
def ofUnit {α β : Type} [Scalar α] (c : α) (f : View → M β) : M β := do
  let p ← allocWith (Scalar.toBytes c).toArray
  let x ← f ⟨p, 1⟩
  free p
  return x

variable (unit : Nat)

/-- `basic_string_view::basic_string_view()`: [string.view.cons] -/
def empty (this : Ptr) : M Unit := write this ⟨.null, 0⟩
/-- `basic_string_view::basic_string_view(const charT *)`: [string.view.cons] -/
def text (this p : Ptr) : M Unit := do write this (← ofText unit p)
/-- `basic_string_view::basic_string_view(const charT *, size_type)`: [string.view.cons] -/
def part (this p : Ptr) (n : UInt64) : M Unit := write this ⟨p, n.toNat⟩
/-- `basic_string_view::basic_string_view(const basic_string_view &)` -/
def ofView (this other : Ptr) : M Unit := copy size_of this other
/-- `basic_string_view::operator=(const basic_string_view &)` -/
def assign (this other : Ptr) : M Ptr := do
  copy size_of this other
  return this
/-- `basic_string_view::~basic_string_view()` -/
def finish (_this : Ptr) : M Unit := pure ()

/-- `basic_string_view::data()`, `basic_string_view::begin()`, `basic_string_view::cbegin()`: [string.view.access], [string.view.iterators] -/
def data (this : Ptr) : M Ptr := return (← read this).data
/-- `basic_string_view::end()`, `basic_string_view::cend()` -/
def end_ (this : Ptr) : M Ptr := do
  let v ← read this
  return v.at_ unit v.size
/-- `basic_string_view::size()`, `basic_string_view::length()`: [string.view.capacity] -/
def size (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 8)
/-- `basic_string_view::empty()` -/
def isEmpty (this : Ptr) : M Bool := return (← size this) == 0

/-- `basic_string_view::operator[](size_type)`: [string.view.access]; behind the last character it has no meaning. -/
def index (this : Ptr) (i : UInt64) : M Ptr := do
  let v ← read this
  if i.toNat ≥ v.size then undefined "a character behind the end of a string_view"
  return v.at_ unit i.toNat
/-- `basic_string_view::at(size_type)` -/
def at_ (this : Ptr) (i : UInt64) : M Ptr := do
  if i ≥ (← size this) then thrown "std::out_of_range"
  index unit this i
/-- `basic_string_view::front()` -/
def front (this : Ptr) : M Ptr := index unit this 0
/-- `basic_string_view::back()` -/
def back (this : Ptr) : M Ptr := do index unit this ((← size this) - 1)

/-- `basic_string_view::remove_prefix(size_type)`: [string.view.modifiers] -/
def removePrefix (this : Ptr) (n : UInt64) : M Unit := do
  let v ← read this
  if n.toNat > v.size then undefined "more characters go than a string_view has"
  write this ⟨v.at_ unit n.toNat, v.size - n.toNat⟩
/-- `basic_string_view::remove_suffix(size_type)` -/
def removeSuffix (this : Ptr) (n : UInt64) : M Unit := do
  let v ← read this
  if n.toNat > v.size then undefined "more characters go than a string_view has"
  write this ⟨v.data, v.size - n.toNat⟩

/-- `basic_string_view::substr(size_type, size_type)`: [string.view.ops] -/
def substr (result this : Ptr) (pos n : UInt64) : M Unit := do write result (← View.substr unit (← read this) pos n)

/-- `basic_string_view::find(basic_string_view, size_type)`: [string.view.find], as are the others that look for something. An argument that is an object comes as its place. -/
def find (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .find unit (← read this) (← read what) from_
/-- `basic_string_view::find(const charT *, size_type)` -/
def findText (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .find unit (← read this) (← ofText unit what) from_
/-- `basic_string_view::find(charT, size_type)` -/
def findUnit {α : Type} [Scalar α] (this : Ptr) (c : α) (from_ : UInt64) : M UInt64 := ofUnit c fun w => do View.find .find unit (← read this) w from_
/-- `basic_string_view::rfind(basic_string_view, size_type)` -/
def rfind (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .rfind unit (← read this) (← read what) from_
/-- `basic_string_view::rfind(const charT *, size_type)` -/
def rfindText (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .rfind unit (← read this) (← ofText unit what) from_
/-- `basic_string_view::rfind(charT, size_type)` -/
def rfindUnit {α : Type} [Scalar α] (this : Ptr) (c : α) (from_ : UInt64) : M UInt64 := ofUnit c fun w => do View.find .rfind unit (← read this) w from_
/-- `basic_string_view::find_first_of(basic_string_view, size_type)` -/
def findFirstOf (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .firstOf unit (← read this) (← read what) from_
/-- `basic_string_view::find_first_of(const charT *, size_type)` -/
def findFirstOfText (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .firstOf unit (← read this) (← ofText unit what) from_
/-- `basic_string_view::find_last_of(basic_string_view, size_type)` -/
def findLastOf (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .lastOf unit (← read this) (← read what) from_
/-- `basic_string_view::find_last_of(const charT *, size_type)` -/
def findLastOfText (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .lastOf unit (← read this) (← ofText unit what) from_
/-- `basic_string_view::find_first_not_of(const charT *, size_type)` -/
def findFirstNotOfText (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .firstNotOf unit (← read this) (← ofText unit what) from_
/-- `basic_string_view::find_first_not_of(charT, size_type)` -/
def findFirstNotOfUnit {α : Type} [Scalar α] (this : Ptr) (c : α) (from_ : UInt64) : M UInt64 := ofUnit c fun w => do View.find .firstNotOf unit (← read this) w from_
/-- `basic_string_view::find_last_not_of(const charT *, size_type)` -/
def findLastNotOfText (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .lastNotOf unit (← read this) (← ofText unit what) from_
/-- `basic_string_view::find_last_not_of(charT, size_type)` -/
def findLastNotOfUnit {α : Type} [Scalar α] (this : Ptr) (c : α) (from_ : UInt64) : M UInt64 := ofUnit c fun w => do View.find .lastNotOf unit (← read this) w from_

/-- `basic_string_view::starts_with(basic_string_view)`: [string.view.ops] -/
def startsWith (this what : Ptr) : M Bool := do View.startsWith unit (← read this) (← read what)
/-- `basic_string_view::starts_with(const charT *)` -/
def startsWithText (this what : Ptr) : M Bool := do View.startsWith unit (← read this) (← ofText unit what)
/-- `basic_string_view::starts_with(charT)` -/
def startsWithUnit {α : Type} [Scalar α] (this : Ptr) (c : α) : M Bool := ofUnit c fun w => do View.startsWith unit (← read this) w
/-- `basic_string_view::ends_with(basic_string_view)`: [string.view.ops] -/
def endsWith (this what : Ptr) : M Bool := do View.endsWith unit (← read this) (← read what)
/-- `basic_string_view::ends_with(const charT *)` -/
def endsWithText (this what : Ptr) : M Bool := do View.endsWith unit (← read this) (← ofText unit what)
/-- `basic_string_view::ends_with(charT)` -/
def endsWithUnit {α : Type} [Scalar α] (this : Ptr) (c : α) : M Bool := ofUnit c fun w => do View.endsWith unit (← read this) w

/-- `basic_string_view::compare(basic_string_view)`: [string.view.ops] -/
def compare (this other : Ptr) : M Int32 := return Int32.ofInt (← View.compare unit (← read this) (← read other))
/-- `operator==(basic_string_view, type_identity_t)`, `operator==(basic_string_view, basic_string_view)`: [string.view.comparison] -/
def equal (a b : Ptr) : M Bool := do View.equal unit (← read a) (← read b)

end Node.Cpp.Std.StringView
