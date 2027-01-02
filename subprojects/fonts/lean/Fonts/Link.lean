import Fonts.Shape

/-!
# Offsets that lead somewhere

Structures refer to each other by offsets, which most often count from the start of the table that has them, and in a record from the
start of the table that the record is in (`otff#data-types`). So an offset is kept with the window that it counts from, and with how to
read what it leads to. Nothing behind it is read before somebody asks for it. -/

namespace Fonts

/-- An offset, and the window that begins where it counts from.
[`otff#data-types/39,41`] -/
structure Place where
  offset : Nat
  base : Bytes
deriving Inhabited

namespace Place

/-- An offset of 0 says that there is nothing (`otff#data-types`).
[`otff#data-types/17-20`] -/
def isNull (p : Place) : Bool := p.offset = 0

/-- The window that begins there. -/
def bytes (p : Place) : Read Bytes := p.base.drop p.offset

/-- What is there, read by `target`, or nothing: an offset of 0 leads nowhere (`otff#data-types/45`).
[`otff#data-types/44`] -/
def read? {α : Type} (p : Place) (target : Bytes → Read α) : Read (Option α) :=
  if p.isNull then .ok none else some <$> (p.bytes >>= target)

/-- What is there, where the standard does not allow that there is nothing: a font has a table there, even one that says nothing
(`otff#data-types/46`). One that has none all the same is to be expected (`otff#data-types/47`), and is a fault with a name. -/
def read {α : Type} (p : Place) (target : Bytes → Read α) : Read α := do
  let some x ← p.read? target | throw "no table where the standard has one"
  return x

end Place

/-- An offset that leads to a structure of one type.
[`otff#data-types/38`] -/
structure Link (α : Type) extends Place where
  target : Bytes → Read α

namespace Link

variable {α : Type}

instance : Inhabited (Link α) := ⟨⟨default, fun _ => Bytes.beyond⟩⟩

/-- What is there, or nothing.
[`otff#data-types/42,43`] -/
def get? (l : Link α) : Read (Option α) := l.toPlace.read? l.target

/-- What is there, where the standard does not allow that there is nothing. -/
def get (l : Link α) : Read α := l.toPlace.read l.target

end Link

end Fonts
