import Raster.Bitmap
import Raster.Layout

/-!
# Exif: which way up a picture is, and how large by its resolution (CIPA DC-008, edition 2024; spec 066 FR7)

What a camera writes beside its picture is a structure of TIFF: a header, and directories with an entry for each thing that is said. Six of these entries change what a page shows, and they are read here as the text has them.
What the browsers do otherwise is in `Images.Exif.Browser.Chromium`, `.Firefox` and `.Webkit`.

The text may not be quoted, so that its sentences stand here as numbers: `[CIPA DC-008: 4.6.2/1]` is the first one of section 4.6.2. `spec-data/cipa-dc-008/2024/examples.txt` says in our own words what each asks for, with a
file on either side of it.
-/

namespace Images.Exif

open Raster (Orientation)

/-! ## The structure (4.5.2, 4.6.2) -/

/-- Which byte of a number stands first: the lowest one, `II`, or the highest one, `MM`. Both are read. [CIPA DC-008: 4.5.2/21; 4.8.4.1/1] -/
inductive ByteOrder where
  | II
  | MM
deriving Repr, DecidableEq

/-- A structure from its header on. Every offset counts from its first byte. [CIPA DC-008: 4.6.2/37; 4.7.2.5/2] -/
structure Tiff where
  data : ByteArray
  order : ByteOrder

/-- The number in so many bytes at an offset, if they are all there. -/
def Tiff.number? (t : Tiff) (offset bytes : Nat) : Option Nat :=
  if offset + bytes ≤ t.data.size then some (match t.order with | .II => Raster.littleEndian t.data offset bytes | .MM => Raster.bigEndian t.data offset bytes) else none

/-- The header: two letters for the byte order, 42, and where the first directory begins. Nothing else is one. [CIPA DC-008: 4.5.2/17, 21 to 24; 4.7.2.5/1] -/
def header? (data : ByteArray) : Option (Tiff × Nat) := do
  let order ← if data.extract 0 2 = ⟨#[0x49, 0x49]⟩ then some .II else if data.extract 0 2 = ⟨#[0x4D, 0x4D]⟩ then some .MM else none
  let t : Tiff := { data, order }
  guard ((← t.number? 2 2) = 42)
  return (t, ← t.number? 4 4)

/-- What kind of values an entry has, by the numbers of the text. [CIPA DC-008: 4.6.2/16, 17, 20, 21, 23, 24, 26] -/
inductive FieldType where
  | BYTE
  | ASCII
  | SHORT
  | LONG
  | RATIONAL
  | UNDEFINED
  | SLONG
  | SRATIONAL
  | «UTF-8»
deriving Repr, DecidableEq

/-- The type with this number. [CIPA DC-008: 4.6.2/15 to 17, 20, 21, 23, 24, 26] -/
def FieldType.of? : Nat → Option FieldType
  | 1 => some .BYTE
  | 2 => some .ASCII
  | 3 => some .SHORT
  | 4 => some .LONG
  | 5 => some .RATIONAL
  | 7 => some .UNDEFINED
  | 9 => some .SLONG
  | 10 => some .SRATIONAL
  | 129 => some .«UTF-8»
  | _ => none

/-- How many bytes one value has. [CIPA DC-008: 4.6.2/16, 17, 20, 21, 23, 24, 26, 33 to 35] -/
def FieldType.size : FieldType → Nat
  | .BYTE | .ASCII | .UNDEFINED | .«UTF-8» => 1
  | .SHORT => 2
  | .LONG | .SLONG => 4
  | .RATIONAL | .SRATIONAL => 8

/-- An entry of a directory: what it is about, and how many values of which type it has. `place` is where its last four bytes are. [CIPA DC-008: 4.6.2/3 to 7, 12, 32] -/
structure Field where
  tag : Nat
  type : FieldType
  count : Nat
  place : Nat

/-- The entry at an offset: 2 bytes for its tag, 2 for its type, 4 for its count and 4 for the value or where that is. One of a type that there is none of says nothing. [CIPA DC-008: 4.6.2/3 to 7] -/
def Tiff.field? (t : Tiff) (offset : Nat) : Option Field := do
  let (tag, type, count, _) := (← t.number? offset 2, ← t.number? (offset + 2) 2, ← t.number? (offset + 4) 4, ← t.number? (offset + 8) 4)
  return { tag, type := ← FieldType.of? type, count, place := offset + 8 }

/-- The entries of the directory at an offset: their number in 2 bytes, and 12 bytes for each. Those that are not there any more say nothing. [CIPA DC-008: 4.6.2/1, 3; 4.6.3.1.1/2] -/
def Tiff.directory (t : Tiff) (offset : Nat) : List Field :=
  (List.range ((t.number? offset 2).getD 0)).filterMap fun i => t.field? (offset + 2 + 12 * i)

/-- Where the values of an entry begin: in its last four bytes, from the left, when they fit there, and else at the offset that stands in these. [CIPA DC-008: 4.6.2/37 to 40] -/
def Tiff.valuesOf? (t : Tiff) (f : Field) : Option Nat := if f.count * f.type.size ≤ 4 then some f.place else t.number? f.place 4

/-- The value of an entry that has one whole number without a sign, of one of these types. [CIPA DC-008: 4.6.2/20, 32, 34] -/
def Tiff.whole? (t : Tiff) (types : List FieldType) (f : Field) : Option Nat :=
  if f.count = 1 && types.contains f.type then do t.number? (← t.valuesOf? f) f.type.size else none

/-- The value of an entry that has one fraction without a sign: what is above its line, and what is below. [CIPA DC-008: 4.6.2/21, 22] -/
def Tiff.ratio? (t : Tiff) (f : Field) : Option (Nat × Nat) :=
  if f.count = 1 && f.type = .RATIONAL then do
    let place ← t.valuesOf? f
    return (← t.number? place 4, ← t.number? (place + 4) 4)
  else none

/-- What the first entry with this tag says that has such a value. No tag stands twice, for they ascend, and where one does, no text says which of them counts. [CIPA DC-008: 4.6.2/12, 41] -/
def find? {α : Type} (fields : List Field) (tag : Nat) (value? : Field → Option α) : Option α := fields.findSome? fun f => if f.tag = tag then value? f else none

/-! ## Which way up (4.6.5.1.6) -/

/-- Turned by a quarter, clockwise. -/
def quarter (o : Orientation) : Orientation := { o with quarters := o.quarters + 1 }

/-- Reversed from left to right. -/
def reversed (o : Orientation) : Orientation := { o with isFlipped := !o.isFlipped }

/-- Which way up the picture with this number is shown: 1 as it is stored, 6, 3 and 8 each turned by a quarter more, and 2, 4, 5 and 7 what 1, 3, 6 and 8 are in a mirror. There is no other number.
[CIPA DC-008: 4.6.5.1.6/2, 17 to 24] -/
def orientation? : Nat → Option Orientation
  | 1 => some {}
  | 6 => some (quarter {})
  | 3 => some (quarter (quarter {}))
  | 8 => some (quarter (quarter (quarter {})))
  | 2 => some (reversed {})
  | 5 => some (reversed (quarter {}))
  | 4 => some (reversed (quarter (quarter {})))
  | 7 => some (reversed (quarter (quarter (quarter {}))))
  | _ => none

/-! ## What is said of a picture -/

/-- The entries that change what a page shows. One that isn't there is none: the defaults that the text has for some of them change nothing for a page (`docs/open-points.md`). -/
structure Attributes where
  orientation? : Option Orientation := none
  XResolution? : Option (Nat × Nat) := none
  YResolution? : Option (Nat × Nat) := none
  ResolutionUnit? : Option Nat := none
  PixelXDimension? : Option Nat := none
  PixelYDimension? : Option Nat := none
deriving Repr, DecidableEq

/-- Where Exif's own directory begins, by the entry 34665 of the first one. [CIPA DC-008: 4.6.3.1/2; 4.6.3.1.1/1] -/
def ownDirectory? (t : Tiff) (first : List Field) : Option Nat := find? first 34665 (t.whole? [.LONG])

/-- What a structure says: the way up and the resolution in its first directory, and the size in Exif's own. The directory behind the first one is about the small picture. None when the header is none.
[CIPA DC-008: 4.5.2/18; 4.5.4/10, 11; 4.6.5/8; 4.6.5.1.6/2; 4.6.5.1.8/1, 3; 4.6.5.1.9/1, 3; 4.6.5.1.11/1, 4; 4.6.6/8; 4.6.6.3.1/5; 4.6.6.3.2/5; 4.7.2.4/1, 2] -/
def attributes? (data : ByteArray) : Option Attributes := do
  let (t, offset) ← header? data
  let first := t.directory offset
  let own := (ownDirectory? t first).elim [] t.directory
  return {
    orientation? := find? first 274 fun f => t.whole? [.SHORT] f >>= orientation?
    XResolution? := find? first 282 t.ratio?
    YResolution? := find? first 283 t.ratio?
    ResolutionUnit? := find? first 296 (t.whole? [.SHORT])
    PixelXDimension? := find? own 40962 (t.whole? [.SHORT, .LONG])
    PixelYDimension? := find? own 40963 (t.whole? [.SHORT, .LONG])
  }

/-- What of it a page shows: the way up, and the size of an element, where that isn't the one of its picture. -/
structure Said where
  way : Orientation := {}
  size? : Option (Nat × Nat) := none
deriving Repr, DecidableEq

/-- The size that an element has by the resolution: "physicalWidth × 72 / resX is dimX; physicalHeight × 72 / resY is dimY; resUnit is 2 (Inch)" (HTML §4.8.4.3.6), for positive numbers. So 2 is an inch. Exif has the width and the
height as the columns and rows stand in the file. [CIPA DC-008: 4.6.5.1.6/5; 4.6.5.1.11/4] -/
def Attributes.size? (own : Attributes) (physicalWidth physicalHeight : Nat) : Option (Nat × Nat) := do
  let (dimX, dimY) := (← own.PixelXDimension?, ← own.PixelYDimension?)
  let (x, perX) ← own.XResolution?
  let (y, perY) ← own.YResolution?
  guard (0 < dimX && 0 < dimY && 0 < x && 0 < perX && 0 < y && 0 < perY)
  guard (physicalWidth * 72 * perX = dimX * x && physicalHeight * 72 * perY = dimY * y && own.ResolutionUnit? = some 2)
  return (dimX, dimY)

/-- What a page shows of a picture with this width and height. "Since the density-corrected natural width and height of an image take into account any orientation specified in its metadata" (HTML §4.8.3) a size is turned with the
picture. Without an entry it stands as it is stored. [CIPA DC-008: 4.6.5.1.6/2] -/
def Attributes.said (own : Attributes) (width height : Nat) : Said :=
  let way := own.orientation?.getD {}
  { way, size? := (own.size? width height).map fun (w, h) => way.size w h }

end Images.Exif
