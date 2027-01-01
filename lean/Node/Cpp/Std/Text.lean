import Node.Cpp.Std.Open
import Node.Cpp.Std.View

/-!
# `std::basic_string`

[basic.string]: characters one behind the other, with a zero behind the last one ([string.accessors]: `data() + size()` leads to one). A string that has room for
15 bytes or fewer keeps them in itself. The standard leaves that open, and what a program sees of it is the capacity. In memory a string is 32 bytes, as GNU's
library has it: where its characters are at 0, how many at 8, and from 16 on either the characters themselves or for how many there is room.

`unit` is the number of bytes of a character: 1 for `std::string`, 2 for `std::u16string`.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Text

variable (unit : Nat)

/-- For how many characters there is room in the string itself, without the zero. -/
def own : Nat := Open.inString / unit - 1

/-- [string.accessors], `data`. -/
def data (this : Ptr) : M Ptr := load Ptr this
/-- [string.capacity], `size`. -/
def size (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 8)).toNat

/-- [string.accessors]: the view of a string. -/
def view (this : Ptr) : M View := return ⟨← data this, ← size this⟩

def isInside (this : Ptr) : M Bool := return (← data this) == this +ₚ 16

/-- [string.capacity], `capacity`. -/
def capacity (this : Ptr) : M Nat := do if ← isInside this then return own unit else return (← load UInt64 (this +ₚ 16)).toNat

/-- The number of characters changes, and the zero stands behind the last one. -/
def setSize (this : Ptr) (n : Nat) : M Unit := do
  store (this +ₚ 8) (toSize n)
  zero unit ((← data this) +ₚ unit * n)

/-- An empty string, whatever was at the place before. -/
def begin (this : Ptr) : M Unit := do
  store this (this +ₚ 16)
  setSize unit this 0

/-- Memory of its own for `n` characters and the zero. The characters that are there are lost. -/
def take (this : Ptr) (n : Nat) : M Unit := do
  if ← isInside this then pure () else free (← data this)
  let p ← alloc (unit * (n + 1))
  store this p
  store (this +ₚ 16) (toSize n)

/-- [string.cons]: a new string with the characters of a view. Longer than fits into the string, it has room for just these. -/
def ofView (this : Ptr) (v : View) : M Unit := do
  begin unit this
  if v.size > own unit then take unit this v.size
  copy (unit * v.size) (← data this) v.data
  setSize unit this v.size

/-- [string.cons], from another one that may be taken apart: its memory goes over, and it is empty then ("valid but unspecified" for the standard). -/
def ofMoved (this other : Ptr) : M Unit := do
  begin unit this
  let n ← size other
  if ← isInside other then copy (unit * n) (this +ₚ 16) (other +ₚ 16) else do
    store this (← data other)
    store (this +ₚ 16) (← load UInt64 (other +ₚ 16))
    store other (other +ₚ 16)
  setSize unit this n
  setSize unit other 0

/-- [string.cons], the destructor. -/
def finish (this : Ptr) : M Unit := do if ← isInside this then pure () else free (← data this)

/-- [string.capacity], `reserve`: there is room for `n` characters behind it; nothing happens when there is already. -/
def reserve (this : Ptr) (n : Nat) : M Unit := do
  let room ← capacity unit this
  if n ≤ room then return
  let n := Open.ofString room n
  let v ← view this
  let p ← alloc (unit * (n + 1))
  copy (unit * (v.size + 1)) p v.data
  finish this
  store this p
  store (this +ₚ 16) (toSize n)

/-- [string.replace]: the `n` characters from `pos` on go, and those of a view come. The view may lead into the string itself, so its characters are read before
anything moves. -/
def replace (this : Ptr) (pos n : Nat) (v : View) : M Unit := do
  let old ← size this
  if pos > old then thrown "std::out_of_range"
  let n := min n (old - pos)
  let new ← if v.size = 0 then pure [] else readBytes v.data (unit * v.size)
  let behind ← if pos + n = old then pure [] else readBytes ((← data this) +ₚ unit * (pos + n)) (unit * (old - pos - n))
  reserve unit this (old - n + v.size)
  let p ← data this
  if new ≠ [] then writeBytes (p +ₚ unit * pos) new
  if behind ≠ [] then writeBytes (p +ₚ unit * (pos + v.size)) behind
  setSize unit this (old - n + v.size)

/-- [string.append]: the characters of a view come behind the others. -/
def append (this : Ptr) (v : View) : M Unit := do replace unit this (← size this) 0 v

/-- [string.assign]: the characters of a view, and nothing else. -/
def assign (this : Ptr) (v : View) : M Unit := do replace unit this 0 (← size this) v

/-- [string.insert] -/
def insert (this : Ptr) (pos : Nat) (v : View) : M Unit := replace unit this pos 0 v

/-- [string.erase] -/
def erase (this : Ptr) (pos n : Nat) : M Unit := replace unit this pos n ⟨.null, 0⟩

/-- A character by its number, `n` times, as bytes. -/
def many (n c : Nat) : List Byte := (List.replicate n (digits c unit)).flatten

/-- [string.append], with one character `n` times. -/
def appendMany (this : Ptr) (n c : Nat) : M Unit := do
  let old ← size this
  reserve unit this (old + n)
  if n ≠ 0 then writeBytes ((← data this) +ₚ unit * old) (many unit n c)
  setSize unit this (old + n)

/-- [string.capacity], `resize`: characters go at the end, or zeros come. -/
def resize (this : Ptr) (n : Nat) (c : Nat := 0) : M Unit := do
  let old ← size this
  if n ≤ old then setSize unit this n else appendMany unit this (n - old) c

/-- [string.cons], `operator=` with another string. Nothing happens when it is the same one. -/
def assignCopy (this other : Ptr) : M Unit := do if this == other then return else assign unit this (← view other)

/-- [string.cons], `operator=` with one that may be taken apart. -/
def assignMoved (this other : Ptr) : M Unit := do
  if this == other then return
  -- What fits into the other one itself is copied, so this one keeps its memory.
  if ← isInside other then
    assign unit this (← view other)
    setSize unit other 0
  else do
    finish this
    ofMoved unit this other

/-- [string.access]: the place of a character; the zero at the end has one, too. -/
def index (this : Ptr) (i : Nat) : M Ptr := do
  if i > (← size this) then undefined "a character behind the end of a string"
  return (← data this) +ₚ unit * i

/-- [string.access], `at`. -/
def checked (this : Ptr) (i : Nat) : M Ptr := do
  if i ≥ (← size this) then thrown "std::out_of_range"
  index unit this i

/-- [string.erase], `pop_back`. -/
def popBack (this : Ptr) : M Unit := do
  let n ← size this
  if n = 0 then undefined "the last character of an empty string"
  setSize unit this (n - 1)

/-- [string.swap]: the characters change places, and the memory with them. -/
def swap (this other : Ptr) : M Unit := do
  if this == other then return
  let t ← alloc 32
  ofMoved unit t this
  ofMoved unit this other
  ofMoved unit other t
  Node.Cpp.free t

/-- [string.op.plus]: a new string with the characters of two views. -/
def plus (result : Ptr) (v w : View) : M Unit := do
  begin unit result
  reserve unit result (v.size + w.size)
  append unit result v
  append unit result w

/-- [string.op.plus], where the left one may be taken apart. -/
def plusMoved (result left : Ptr) (w : View) : M Unit := do
  append unit left w
  ofMoved unit result left

/-- [string.op.plus], where the right one may be taken apart. -/
def plusBefore (result : Ptr) (v : View) (right : Ptr) : M Unit := do
  insert unit right 0 v
  ofMoved unit result right

end Node.Cpp.Std.Text

/-!
## The members of the class

Each stands under its declaration in C++. Where a clause says what a function does by that of another one, the function here does it by that one.
-/

namespace Node.Cpp.Std.StringOf

open Text

variable (unit : Nat)

/-- `sizeof(basic_string)` -/
def size_of : Nat := 32

/-- `basic_string::basic_string()`: [string.cons] -/
def empty (this : Ptr) : M Unit := begin unit this
/-- `basic_string::basic_string(const allocator &)` -/
def emptyWith (this _allocator : Ptr) : M Unit := begin unit this
/-- `basic_string::basic_string(const basic_string &)`: [string.cons] -/
def ofString (this other : Ptr) : M Unit := do ofView unit this (← view other)
/-- `basic_string::basic_string(basic_string &&)`: [string.cons] -/
def ofMoved (this other : Ptr) : M Unit := Text.ofMoved unit this other
/-- `basic_string::basic_string(const charT *)`: [string.cons] -/
def text (this p : Ptr) : M Unit := do ofView unit this (← View.ofText unit p)
/-- `basic_string::basic_string(const charT *, size_type)` -/
def part (this p : Ptr) (n : UInt64) : M Unit := ofView unit this ⟨p, n.toNat⟩
/-- `basic_string::basic_string(const basic_string_view &)`: [string.cons], from what can become a view. -/
def ofStringView (this v : Ptr) : M Unit := do ofView unit this (← View.read v)
/-- `basic_string::basic_string(size_type, charT)`: [string.cons] -/
def ofUnits {α : Type} [Scalar α] (this : Ptr) (n : UInt64) (c : α) : M Unit := do
  let bytes := (List.replicate n.toNat (Scalar.toBytes c)).flatten
  let p ← allocWith bytes.toArray
  ofView unit this ⟨p, n.toNat⟩
  Node.Cpp.free p
/-- `basic_string::basic_string(const basic_string &, size_type, size_type, const allocator &)`: [string.cons] -/
def ofPart (this other : Ptr) (pos n : UInt64) (_allocator : Ptr) : M Unit := do ofView unit this (← View.substr unit (← view other) pos n)

/-- `basic_string::basic_string(InputIterator, InputIterator)`: [string.cons] -/
def ofRange (InputIterator : Range) (this first last : Ptr) : M Unit := do
  let all := (← InputIterator.places first last).toArray
  let p ← alloc (unit * all.size)
  each all.size fun i => InputIterator.make (p +ₚ unit * i) all[i]!
  ofView unit this ⟨p, all.size⟩
  Node.Cpp.free p

/-- `basic_string::~basic_string()` -/
def finish (this : Ptr) : M Unit := Text.finish this

/-- `basic_string::operator=(const basic_string &)`: [string.cons] -/
def assign (this other : Ptr) : M Ptr := do
  assignCopy unit this other
  return this
/-- `basic_string::operator=(basic_string &&)`: [string.cons] -/
def assignMoved (this other : Ptr) : M Ptr := do
  Text.assignMoved unit this other
  return this
/-- `basic_string::operator=(const charT *)`, `basic_string::assign(const charT *)`: [string.cons], [string.assign] -/
def assignText (this p : Ptr) : M Ptr := do
  Text.assign unit this (← View.ofText unit p)
  return this
/-- `basic_string::operator=(const basic_string_view &)`, `basic_string::assign(const basic_string_view &)` -/
def assignView (this v : Ptr) : M Ptr := do
  Text.assign unit this (← View.read v)
  return this
/-- `basic_string::assign(const charT *, size_type)`: [string.assign] -/
def assignPart (this p : Ptr) (n : UInt64) : M Ptr := do
  Text.assign unit this ⟨p, n.toNat⟩
  return this
/-- `basic_string::operator=(charT)`: [string.cons] -/
def assignUnit {α : Type} [Scalar α] (this : Ptr) (c : α) : M Ptr := do
  StringView.ofUnit c (Text.assign unit this)
  return this

/-- `basic_string::data()`, `basic_string::c_str()`: [string.accessors] -/
def data (this : Ptr) : M Ptr := Text.data this
/-- `basic_string::operator basic_string_view()`: [string.accessors] -/
def toView (result this : Ptr) : M Unit := do View.write result (← view this)
/-- `basic_string::begin()`, `basic_string::cbegin()`: [string.iterators] -/
def begin_ (result this : Ptr) : M Unit := do store result (← Text.data this)
/-- `basic_string::end()`, `basic_string::cend()` -/
def end_ (result this : Ptr) : M Unit := do
  let v ← view this
  store result (v.at_ unit v.size)

/-- `basic_string::size()`, `basic_string::length()`: [string.capacity] -/
def size (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 8)
/-- `basic_string::empty()` -/
def isEmpty (this : Ptr) : M Bool := return (← size this) == 0
/-- `basic_string::capacity()`: [string.capacity] -/
def capacity (this : Ptr) : M UInt64 := return toSize (← Text.capacity unit this)
/-- `basic_string::reserve(size_type)`: [string.capacity] -/
def reserve (this : Ptr) (n : UInt64) : M Unit := Text.reserve unit this n.toNat
/-- `basic_string::resize(size_type)`: [string.capacity] -/
def resize (this : Ptr) (n : UInt64) : M Unit := Text.resize unit this n.toNat
/-- `basic_string::clear()` -/
def clear (this : Ptr) : M Unit := setSize unit this 0

/-- `basic_string::operator[](size_type)`: [string.access] -/
def index (this : Ptr) (i : UInt64) : M Ptr := Text.index unit this i.toNat
/-- `basic_string::at(size_type)`: [string.access] -/
def at_ (this : Ptr) (i : UInt64) : M Ptr := checked unit this i.toNat
/-- `basic_string::front()` -/
def front (this : Ptr) : M Ptr := do
  if ← isEmpty this then undefined "the first character of an empty string"
  Text.data this
/-- `basic_string::back()` -/
def back (this : Ptr) : M Ptr := do
  if ← isEmpty this then undefined "the last character of an empty string"
  Text.index unit this ((← Text.size this) - 1)

/-- `basic_string::operator+=(const basic_string &)`, `basic_string::append(const basic_string &)`: [string.op.append], [string.append] -/
def append (this other : Ptr) : M Ptr := do
  Text.append unit this (← view other)
  return this
/-- `basic_string::operator+=(const basic_string_view &)`, `basic_string::append(const basic_string_view &)` -/
def appendView (this v : Ptr) : M Ptr := do
  Text.append unit this (← View.read v)
  return this
/-- `basic_string::operator+=(const charT *)`, `basic_string::append(const charT *)` -/
def appendText (this p : Ptr) : M Ptr := do
  Text.append unit this (← View.ofText unit p)
  return this
/-- `basic_string::append(const charT *, size_type)` -/
def appendPart (this p : Ptr) (n : UInt64) : M Ptr := do
  Text.append unit this ⟨p, n.toNat⟩
  return this
/-- `basic_string::append(ForwardIterator, ForwardIterator)`: like the string of the range ([string.append]). -/
def appendRange (ForwardIterator : Range) (this first last : Ptr) : M Ptr := do
  let t ← alloc 32
  ofRange unit ForwardIterator t first last
  Text.append unit this (← view t)
  Text.finish t
  Node.Cpp.free t
  return this
/-- `basic_string::append(size_type, charT)`: [string.append] -/
def appendUnits {α : Type} [Scalar α] (this : Ptr) (n : UInt64) (c : α) : M Ptr := do
  let p ← allocWith (List.replicate n.toNat (Scalar.toBytes c)).flatten.toArray
  Text.append unit this ⟨p, n.toNat⟩
  Node.Cpp.free p
  return this
/-- `basic_string::operator+=(charT)`: [string.op.append] -/
def appendUnit {α : Type} [Scalar α] (this : Ptr) (c : α) : M Ptr := appendUnits unit this 1 c
/-- `basic_string::push_back(charT)`: [string.append] -/
def pushBack {α : Type} [Scalar α] (this : Ptr) (c : α) : M Unit := discard (appendUnits unit this 1 c)
/-- `basic_string::pop_back()`: [string.erase] -/
def popBack (this : Ptr) : M Unit := Text.popBack unit this

/-- `basic_string::insert(size_type, const charT *)`: [string.insert] -/
def insertText (this : Ptr) (pos : UInt64) (p : Ptr) : M Ptr := do
  Text.insert unit this pos.toNat (← View.ofText unit p)
  return this
/-- `basic_string::erase(size_type, size_type)`: [string.erase] -/
def erase (this : Ptr) (pos n : UInt64) : M Ptr := do
  Text.erase unit this pos.toNat n.toNat
  return this
/-- `basic_string::erase(const_iterator, const_iterator)`: [string.erase] -/
def eraseRange (result this first last : Ptr) : M Unit := do
  let start ← Text.data this
  let i := (← distance (← load Ptr first) start unit).toNat
  Text.erase unit this i ((← distance (← load Ptr last) start unit).toNat - i)
  store result ((← Text.data this) +ₚ unit * i)
/-- `basic_string::replace(size_type, size_type, const basic_string &)`: [string.replace] -/
def replaceWith (this : Ptr) (pos n : UInt64) (other : Ptr) : M Ptr := do
  Text.replace unit this pos.toNat n.toNat (← Text.view other)
  return this
/-- `basic_string::replace(size_type, size_type, const charT *)`: [string.replace] -/
def replaceText (this : Ptr) (pos n : UInt64) (p : Ptr) : M Ptr := do
  Text.replace unit this pos.toNat n.toNat (← View.ofText unit p)
  return this
/-- `basic_string::swap(basic_string &)`: [string.swap] -/
def swap (this other : Ptr) : M Unit := Text.swap unit this other

/-- `basic_string::substr(size_type, size_type)`: [string.substr] -/
def substr (result this : Ptr) (pos n : UInt64) : M Unit := do ofView unit result (← View.substr unit (← view this) pos n)

/-- `basic_string::find(const basic_string &, size_type)`: [string.find] says each of these by that of the view. -/
def find (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .find unit (← view this) (← view what) from_
/-- `basic_string::find(const charT *, size_type)` -/
def findText (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .find unit (← view this) (← View.ofText unit what) from_
/-- `basic_string::find(charT, size_type)` -/
def findUnit {α : Type} [Scalar α] (this : Ptr) (c : α) (from_ : UInt64) : M UInt64 :=
  StringView.ofUnit c fun w => do View.find .find unit (← view this) w from_
/-- `basic_string::rfind(charT, size_type)` -/
def rfindUnit {α : Type} [Scalar α] (this : Ptr) (c : α) (from_ : UInt64) : M UInt64 :=
  StringView.ofUnit c fun w => do View.find .rfind unit (← view this) w from_
/-- `basic_string::rfind(const basic_string &, size_type)` -/
def rfind (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .rfind unit (← view this) (← view what) from_
/-- `basic_string::find_last_of(const basic_string_view &, size_type)` -/
def findLastOf (this what : Ptr) (from_ : UInt64) : M UInt64 := do View.find .lastOf unit (← view this) (← View.read what) from_
/-- `basic_string::find_last_of(charT, size_type)` -/
def findLastOfUnit {α : Type} [Scalar α] (this : Ptr) (c : α) (from_ : UInt64) : M UInt64 :=
  StringView.ofUnit c fun w => do View.find .lastOf unit (← view this) w from_

/-- `basic_string::starts_with(basic_string_view)`: [string.starts.with] -/
def startsWith (this v : Ptr) : M Bool := do View.startsWith unit (← view this) (← View.read v)
/-- `basic_string::starts_with(const charT *)` -/
def startsWithText (this p : Ptr) : M Bool := do View.startsWith unit (← view this) (← View.ofText unit p)
/-- `basic_string::starts_with(charT)` -/
def startsWithUnit {α : Type} [Scalar α] (this : Ptr) (c : α) : M Bool := StringView.ofUnit c fun w => do View.startsWith unit (← view this) w
/-- `basic_string::ends_with(basic_string_view)`: [string.ends.with] -/
def endsWith (this v : Ptr) : M Bool := do View.endsWith unit (← view this) (← View.read v)
/-- `basic_string::ends_with(const charT *)` -/
def endsWithText (this p : Ptr) : M Bool := do View.endsWith unit (← view this) (← View.ofText unit p)
/-- `basic_string::ends_with(charT)` -/
def endsWithUnit {α : Type} [Scalar α] (this : Ptr) (c : α) : M Bool := StringView.ofUnit c fun w => do View.endsWith unit (← view this) w
/-- `basic_string::compare(const basic_string &)`: [string.compare] -/
def compare (this other : Ptr) : M Int32 := return Int32.ofInt (← View.compare unit (← view this) (← view other))

/-- `basic_string::operator+(const basic_string &, const basic_string &)`, `operator+(const basic_string &, const basic_string &)`: [string.op.plus]: a copy of the left one gets the right one. -/
def plus (result a b : Ptr) : M Unit := do Text.plus unit result (← view a) (← view b)
/-- `basic_string::operator+(const basic_string &, const charT *)`, `operator+(const basic_string &, const charT *)` -/
def plusText (result a p : Ptr) : M Unit := do Text.plus unit result (← view a) (← View.ofText unit p)
/-- `basic_string::operator+(const charT *, const basic_string &)`, `operator+(const charT *, const basic_string &)` -/
def textPlus (result p b : Ptr) : M Unit := do Text.plus unit result (← View.ofText unit p) (← view b)
/-- `basic_string::operator+(const basic_string &, charT)`, `operator+(const basic_string &, charT)` -/
def plusUnit {α : Type} [Scalar α] (result a : Ptr) (c : α) : M Unit := StringView.ofUnit c fun w => do Text.plus unit result (← view a) w
/-- `operator+(basic_string &&, const basic_string &)`: [string.op.plus]: the left one gets the right one, and becomes the result. -/
def movedPlus (result a b : Ptr) : M Unit := do plusMoved unit result a (← view b)
/-- `operator+(basic_string &&, basic_string &&)`: what the right one has afterwards is open. -/
def movedPlusMoved (result a b : Ptr) : M Unit := do plusMoved unit result a (← view b)
/-- `operator+(basic_string &&, const charT *)` -/
def movedPlusText (result a p : Ptr) : M Unit := do plusMoved unit result a (← View.ofText unit p)
/-- `operator+(basic_string &&, charT)` -/
def movedPlusUnit {α : Type} [Scalar α] (result a : Ptr) (c : α) : M Unit := StringView.ofUnit c (plusMoved unit result a)
/-- `operator+(const basic_string &, basic_string &&)` -/
def plusBeforeMoved (result a b : Ptr) : M Unit := do plusBefore unit result (← view a) b
/-- `operator+(const charT *, basic_string &&)` -/
def textPlusMoved (result p b : Ptr) : M Unit := do plusBefore unit result (← View.ofText unit p) b
/-- `operator+(charT, basic_string &&)` -/
def unitPlusMoved {α : Type} [Scalar α] (result : Ptr) (c : α) (b : Ptr) : M Unit := StringView.ofUnit c fun w => plusBefore unit result w b

/-- `operator==(const basic_string &, const basic_string &)`: [string.cmp] -/
def equal (a b : Ptr) : M Bool := do View.equal unit (← view a) (← view b)
/-- `basic_string::operator==(const basic_string &, const charT *)`, `operator==(const basic_string &, const charT *)` -/
def equalText (a p : Ptr) : M Bool := do View.equal unit (← view a) (← View.ofText unit p)
/-- `operator<(const basic_string &, const basic_string &)`: [string.cmp] -/
def less (a b : Ptr) : M Bool := return (← View.compare unit (← view a) (← view b)) < 0

/-- A string as an element of a container. -/
def element : Element where
  size := size_of
  isPlain := false
  fresh := begin unit
  copy := ofString unit
  move := ofMoved unit
  assign p q := discard (assign unit p q)
  moveAssign p q := discard (assignMoved unit p q)
  finish := finish

end Node.Cpp.Std.StringOf
