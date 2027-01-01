import Compression.Bytes

/-!
# The numbers of a frame, as libjpeg-turbo keeps them

Each has 16 bits: for a block its 64 coefficients row by row, for a lossless frame its samples. A row has no room until something is written into it. So a file of a few bytes doesn't get any by what its header says of the size of
the image.
-/

namespace Images.Jpeg.Libjpeg

/-- Number `k` of a row, which has two bytes for each, the lower one first. -/
@[inline] def numberAt (row : ByteArray) (k : Nat) : UInt16 := row[2 * k]!.toUInt16 ||| row[2 * k + 1]!.toUInt16 <<< 8
@[inline] def setNumber (row : ByteArray) (k : Nat) (v : UInt16) : ByteArray := Compression.setByte (Compression.setByte row (2 * k) v.toUInt8) (2 * k + 1) (v >>> 8).toUInt8

structure Numbers where
  /-- Of each component its rows. One into which nothing was written is empty. -/
  rows : Array (Array ByteArray) := #[]
  /-- Of each component a row with nothing but zeros. -/
  blank : Array ByteArray := #[]
  /-- The row that is worked on, which is not in `rows` for so long, whether it has something, and where its block begins. -/
  row : ByteArray := .empty
  isNew : Bool := false
  base : Nat := 0
  /-- Which component and which row that is. -/
  part : Nat := 0
  line : Nat := 0
deriving Inhabited

namespace Numbers

/-- Take row `y` of component `i` to work on what begins at `base`. -/
def begin (own : Numbers) (i y base : Nat) : Numbers :=
  let { rows, blank, .. } := own
  let (all, rows) := rows.swapAt! i #[]
  let (row, all) := all.swapAt! y .empty
  let isNew := !row.isEmpty
  { rows := rows.set! i all, row := if isNew then row else blank[i]!, blank, isNew, base, part := i, line := y }

/-- Put it back, if something was written. -/
def finish (own : Numbers) : Numbers :=
  let { rows, blank, row, isNew, base, part, line } := own
  { rows := if isNew then rows.modify part (·.set! line row) else rows, blank, row := .empty, isNew := false, base, part, line }

/-- Set a number. A 0 in a row that has nothing changes nothing. -/
@[inline] def set (own : Numbers) (k : Nat) (v : UInt16) : Numbers := if v = 0 && !own.isNew then own else { own with row := setNumber own.row (own.base + k) v, isNew := true }
@[inline] def get (own : Numbers) (k : Nat) : UInt16 := numberAt own.row (own.base + k)

end Numbers

end Images.Jpeg.Libjpeg
