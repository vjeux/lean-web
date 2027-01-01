import Compression.Lzw.Table
import Compression.UpTo

/-!
# LZW as GIF has it (GIF89a, appendix F)

An image is a row of codes, each for one value or for several that came before. The codes here are those of the image's data
sub-blocks one after the other, without the bytes that count them.

GIF89a does not say what a code is that the table does not have. Chromium's decoder, which is Wuffs, refuses it. Those of Firefox
and WebKit go on, and what they do then follows from how they keep the table (`Rules.goesOn`).
-/

namespace Compression.Lzw

/-- What makes a series of codes malformed. -/
inductive Error where
  /-- The minimum code size is none that the values of an image can have: as many bits as they need, which are eight at most, and
  two when they need only one. -/
  | codeSize
  /-- The first code of a new table is no value: a Clear code leaves the table without any entry. -/
  | firstCode
  /-- The table does not have the code, nor will it have it next: a code is a value, or an entry that the codes before it made. -/
  | unknownCode
  /-- What a code stands for has no end: the codes that it leads to lead to one another, or there is no room for all of them
  (`next`). Both take a decoder that goes on. -/
  | endlessSeries
deriving Repr, DecidableEq

/-- What a decoder does with codes that GIF89a does not describe. -/
structure Rules where
  /-- The smallest and the largest minimum code size. -/
  least : Nat
  most : Nat
  /-- Whether a code that the table does not have stands for something. When it is above the next one that the table will have,
  it is taken for that one. When it is the first of a new table, it stands for the last value of what it stood for in the old
  one: a Clear code forgets how many entries there are, and nothing of what they were. -/
  goesOn : Bool
  /-- Whether the last values of all entries are 0 when an image begins. If not, they are what the images before left. -/
  startsAnew : Bool := true
deriving Repr, DecidableEq

/-- Whether an image may have this minimum code size. -/
def Rules.takes (rules : Rules) (size : Nat) : Bool := rules.least ≤ size && size ≤ rules.most

/-- What GIF89a says, where every code has to stand for something. -/
def Rules.standard : Rules := { least := 2, most := 8, goesOn := false }
/-- What Wuffs does, which Chromium has. -/
def Rules.wuffs : Rules := { least := 0, most := 8, goesOn := false }
/-- What Firefox does. -/
def Rules.firefox : Rules := { least := 0, most := 12, goesOn := true, startsAnew := false }
/-- What WebKit does. -/
def Rules.webkit : Rules := { least := 0, most := 11, goesOn := true }

/-- The Clear code, the first one above all values. -/
def clearCode (size : Nat) : Nat := 1 <<< size

/-- The first code for an entry. The one between is End of Information. -/
def firstCode (size : Nat) : Nat := clearCode size + 2

/-- How many codes a decoder has room for. None of 4,096 and more gets an entry, but an entry of the table that it begins with
may lead there. -/
def places : Nat := 4097

/-- The table when an image begins, where each value stands for itself. The others are those of `memory`, the table that it
begins with, and zeros where that ends. A decoder that goes on depends on it, and no other one does (`memory_is_not_seen`). -/
def Table.start (rules : Rules) (size : Nat) (memory : Table) : Table :=
  ((List.range (max memory.size (min (firstCode size) places))).map fun code =>
    let e := memory.entry code
    if code < clearCode size then { e with last := code.toUInt8 }
    else if rules.startsAnew then { e with last := 0 }
    else e).toArray

/-- Where a decoder is. -/
structure State where
  table : Table
  /-- The entry of the last code before `next`, when it is not in the table yet. -/
  entry : Option Entry
  /-- The first code without an entry. -/
  next : Nat
  /-- The code size, the minimum one at first. A code has one bit more. -/
  size : Nat
  /-- The bits of a code that count, as a number: all of them, but see `State.growMask`. -/
  mask : Nat
  /-- The code before, and the first value of what it stands for. A new table has none. -/
  before : Option (Nat × UInt8)
deriving Repr, DecidableEq

/-- After a Clear code, with the code size and the first entry of the beginning. The entries stay where they are, which only a
decoder that goes on can tell. -/
def State.new (size : Nat) (table : Table) : State :=
  { table, entry := none, next := firstCode size, size, mask := 1 <<< (size + 1) - 1, before := none }

/-- Codes get a bit longer when the next one needs it, and never have more than 12. -/
def State.grow (s : State) : State :=
  if s.mask < s.next && s.size < 11 then { s with size := s.size + 1, mask := 1 <<< (s.size + 2) - 1 } else s

/-- The same as Firefox and WebKit have it: the next code is added to the mask when it has none of its bits. For the code sizes
of GIF89a that is `State.grow`. For the smaller ones the mask gets a gap, and bits that belong to the codes after this one. -/
def State.growMask (s : State) : State :=
  if s.next &&& s.mask = 0 && s.next < 4096 then { s with size := s.size + 1, mask := s.mask + s.next } else s

/-- A code of `width` bits under a mask, which may go on in the byte that the last of its bits is in. -/
def readCode (width mask : Nat) : Reader Error Nat := fun data pos =>
  match (Reader.number (8 * ((pos + width + 7) / 8) - pos) data pos : Read Error Nat) with
  | .ok bits _ => .ok (bits &&& mask) (pos + width)
  | .needsInput => .needsInput
  | .error e => .error e

/-- The values that a code stands for, before the ones in `after`. There are at most as many as there are places: more come only
from codes that lead to one another, and `fuel` ends that (`a_series_ends_within_its_places`). -/
def seriesOf (table : Table) (size : Nat) : (fuel code : Nat) → (after : List UInt8) → Option (List UInt8)
  | 0, _, _ => none
  | fuel + 1, code, after =>
    if code < clearCode size then some (code.toUInt8 :: after)
    else if code < places then
      let e := table.entry code
      seriesOf table size fuel e.before (e.last :: after)
    else none

/-- After a code that stands for a series with this first value: the table gets an entry, what the code before stands for with
this value after it. A table that is full stays as it is until a Clear code (cover sheet). -/
def State.enter (s : State) (rules : Rules) (code : Nat) (first : UInt8) : State :=
  let s := match s.before with
    | none => if rules.goesOn then s else s.grow
    | some (before, _) =>
      if s.next < 4096 then
        let s := { s with entry := some ⟨before, first⟩, next := s.next + 1 }
        if rules.goesOn then s.growMask else s.grow
      else s
  { s with before := some (code, first) }

/-- Puts the last entry into the table. -/
def State.settle (s : State) : State :=
  match s.entry with
  | none => s
  | some e => { s with table := s.table.enter (s.next - 1) e, entry := none }

/-- The next code, for a minimum code size. A Clear code can be everywhere, and nothing counts after End of Information. A decoder
is one entry behind the encoder, so a code may stand for the entry that it makes itself: the values of the code before, and the
first of them again. Firefox and WebKit have as much room for the values of a code as they have places for codes, so there may be
one fewer before that first one. -/
def next (rules : Rules) (size : Nat) (s : State) : Reader Error (Next State) := do
  let code ← readCode (s.size + 1) s.mask
  if code = clearCode size then pure (.more .nothing (.new size s.table))
  else if code = clearCode size + 1 then pure (.last .nothing)
  else match s.before with
    | none =>
      if code < clearCode size then pure (.more (.byte code.toUInt8) (s.enter rules code code.toUInt8))
      else if rules.goesOn && code < places then
        pure (.more (.byte (s.table.entry code).last) (s.enter rules code code.toUInt8))
      else .fail .firstCode
    | some (before, first) =>
      if s.next < code && !rules.goesOn then .fail .unknownCode
      else
        let series := if code < s.next then seriesOf s.table size places code []
          else seriesOf s.table size (places - 1) before [first]
        match series with
        | some (value :: values) => pure (.more (.bytes (value :: values).toByteArray) (s.enter rules code value))
        | _ => .fail .endlessSeries

/-- The codes of an image. `memory` is the table that it begins with (`Table.start`). -/
@[inline] def format (rules : Rules) (size : Nat) (memory : Table) : Format State Error where
  start := .new size (.start rules size memory)
  next s _ := next rules size s
  settle := State.settle
  budget left _ := left

/-- What the codes of an image come to. -/
structure Expanded extends Decoded Error where
  /-- What the table holds in the end. In Firefox the next image of the same file begins with it, and the first one with a table
  of zeros. WebKit has a new table for each image; there only the last values of entries are compared. -/
  table : Table

/-- What the codes of an image stand for, with its LZW minimum code size, and the table that they leave. The size comes before
the codes, and so it is looked at first, also when there are none. `area` is how many values the image has, if that is known:
when all of them are there, what follows is not looked at. -/
def expand (size : Nat) (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (memory : Table := #[])
    (area : Option Nat := none) : Expanded :=
  if rules.takes size then
    let format := format rules size memory
    let format := match area with
      | none => format
      | some n => format.upTo n
    let stop := format.runFrom limits data 0 .empty format.start
    { output := stop.out, used := (stop.pos + 7) / 8, ended := stop.why, table := stop.state.table }
  else { output := .empty, used := 0, ended := .error .codeSize, table := memory }

/-- What the codes of an image stand for. -/
def decode (size : Nat) (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (memory : Table := #[])
    (area : Option Nat := none) : Decoded Error :=
  (expand size data limits rules memory area).toDecoded

end Compression.Lzw
