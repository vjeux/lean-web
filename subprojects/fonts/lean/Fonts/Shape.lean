import Fonts.Bytes

/-!
# The data types of a font

OpenType, "OpenType font file", Data Types (`otff#data-types`): each type with the number of its bytes and how a value is read. The names are
the standard's. Numbers of fixed point types keep their integer: a `Fixed` counts in 1/65536, an `F2DOT14` in 1/16384. What the section
says of offsets is in `Fonts.Link`.
-/

namespace Fonts

/-- Four bytes that name a table, a feature, a script, a language or an axis.
[`dvaraxisreg#syntactic-requirements-for-design-variation-axis-tags/1`, `otff#data-types/16,27,31`] -/
structure Tag where
  /-- The four bytes as one number, the first byte the highest. -/
  code : Nat
deriving DecidableEq, Inhabited, Repr

namespace Tag

/-- The tag of up to four characters, filled with spaces (`otff#data-types/33`). Large and small letters are others, so that `dflt` is not `DFLT` (`script-standard#appendix-writing-system-tags/11`,
`script-thaana#appendix-a-writing-system-tags/10`, `script-lao#appendix-a-writing-system-tags/10`).
[`meta#metadata-tags/3`, `otff#data-types/32`] -/
def of (s : String) : Tag :=
  ⟨((s.toList.map Char.toNat ++ [0x20, 0x20, 0x20, 0x20]).take 4).foldl (fun n c => n * 0x100 + c % 0x100) 0⟩

/-- Whether four bytes are a tag: each is from 0x20 to 0x7E, the first is no space, and after a space there are only spaces
(`otff#data-types/28,33,34`). Any four bytes are read as one, and what is none names nothing that the standard has.
[`otff#data-types/29`] -/
def isValid (t : Tag) : Bool :=
  let bytes := [0x1000000, 0x10000, 0x100, 1].map fun d => t.code / d % 0x100
  bytes.all (fun b => 0x20 ≤ b ∧ b ≤ 0x7E) && bytes.head? != some 0x20 && (bytes.dropWhile (· ≠ 0x20)).all (· = 0x20)

/-- The four characters.
[`otff#data-types/30`] -/
def toString (t : Tag) : String :=
  String.ofList ([0x1000000, 0x10000, 0x100, 1].map fun d => Char.ofNat (t.code / d % 0x100))

instance : ToString Tag := ⟨toString⟩
instance : Ord Tag := ⟨fun a b => compare a.code b.code⟩
instance : Hashable Tag := ⟨fun t => hash t.code⟩

end Tag

/-- How the values of a type are stored: in how many bytes, and how one is read.
[`otff#data-types/3`] -/
structure Shape (α : Type) where
  size : Nat
  read : Bytes → Nat → Read α

instance {α : Type} : Inhabited (Shape α) := ⟨0, fun _ _ => Bytes.beyond⟩

/-- [`otff#data-types/4`] -/
@[inline] def uint8 : Shape Nat := ⟨1, Bytes.u8⟩
/-- [`otff#data-types/5`] -/
@[inline] def int8 : Shape Int := ⟨1, Bytes.i8⟩
/-- [`otff#data-types/6`] -/
@[inline] def uint16 : Shape Nat := ⟨2, Bytes.u16⟩
/-- [`otff#data-types/7`] -/
@[inline] def int16 : Shape Int := ⟨2, Bytes.i16⟩
/-- [`otff#data-types/8`] -/
@[inline] def uint24 : Shape Nat := ⟨3, Bytes.u24⟩
/-- [`otff#data-types/9`] -/
@[inline] def uint32 : Shape Nat := ⟨4, Bytes.u32⟩
@[inline] def int32 : Shape Int := ⟨4, Bytes.i32⟩
@[inline] def Fixed : Shape Int := ⟨4, Bytes.i32⟩
/-- [`otff#data-types/11`] -/
@[inline] def FWORD : Shape Int := ⟨2, Bytes.i16⟩
/-- [`otff#data-types/12`] -/
@[inline] def UFWORD : Shape Nat := ⟨2, Bytes.u16⟩
/-- [`otff#data-types/13,23,24,26`] -/
@[inline] def F2DOT14 : Shape Int := ⟨2, Bytes.i16⟩
/-- [`otff#data-types/14,15`] -/
@[inline] def LONGDATETIME : Shape Int := ⟨8, Bytes.i64⟩
/-- [`otff#data-types/17`] -/
@[inline] def Offset8 : Shape Nat := ⟨1, Bytes.u8⟩
/-- [`otff#data-types/18`] -/
@[inline] def Offset16 : Shape Nat := ⟨2, Bytes.u16⟩
/-- [`otff#data-types/19`] -/
@[inline] def Offset24 : Shape Nat := ⟨3, Bytes.u24⟩
/-- [`otff#data-types/20`] -/
@[inline] def Offset32 : Shape Nat := ⟨4, Bytes.u32⟩
/-- [`otff#data-types/21`, `otff#table-version-numbers/15,16`] -/
@[inline] def Version16Dot16 : Shape Nat := ⟨4, Bytes.u32⟩
@[inline] def Tag.shape : Shape Tag := ⟨4, fun b i => Tag.mk <$> b.u32 i⟩

/-- The values of a shape, as something else. -/
def Shape.map {α β : Type} (f : α → β) (s : Shape α) : Shape β := ⟨s.size, fun b i => f <$> s.read b i⟩

/-- An array in a font: `count` values one after the other. None is read before it is asked for.
[`otff#data-types/40`] -/
structure Elems (α : Type) where
  bytes : Bytes
  start : Nat
  count : Nat
  shape : Shape α
deriving Inhabited

namespace Elems

variable {α : Type}

/-- The array of `count` values at an offset. All of it is inside of the window. -/
def of (shape : Shape α) (b : Bytes) (offset count : Nat) : Read (Elems α) :=
  if offset + count * shape.size ≤ b.size then .ok ⟨b, offset, count, shape⟩
  else throw "an array reaches beyond the end"

/-- An array of something else, by a function of each value. -/
def map {β : Type} (f : α → β) (a : Elems α) : Elems β := { a with shape := a.shape.map f }

/-- One value. -/
def get (a : Elems α) (k : Nat) : Read α :=
  if k < a.count then a.shape.read a.bytes (a.start + k * a.shape.size)
  else throw "an index beyond the end of an array"

/-- The first index from `low` on, and before `high`, whose value holds a property, when all values after one that does do so, too: by halves,
as the tables with records in their order are made for. -/
def search (a : Elems α) (is : α → Bool) (low high : Nat) : Read Nat :=
  if h : low < high then do
    let middle := (low + high) / 2
    if is (← a.get middle) then a.search is low middle else a.search is (middle + 1) high
  else return low
termination_by high - low

/-- The first index whose value holds such a property. -/
def first? (a : Elems α) (is : α → Bool) : Read (Option Nat) := do
  let k ← a.search is 0 a.count
  return if k < a.count then some k else none

/-- All values. -/
def toArray (a : Elems α) : Read (Array α) :=
  a.count.foldM (init := Array.emptyWithCapacity a.count) fun k _ r => return r.push (← a.get k)

end Elems

end Fonts
