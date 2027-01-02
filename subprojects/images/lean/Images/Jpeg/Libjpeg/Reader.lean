/- Ported from libjpeg-turbo 3.2.2, and under its licenses, which are in `spec-data/libjpeg-turbo/3.2.2/LICENSE.md` with what is changed. This software is based in part on the work of the Independent JPEG Group. -/
import Images.Jpeg.Libjpeg.Colors
import Images.Jpeg.Machine
import Images.Gen.Jpeg.Typical

/-!
# How libjpeg-turbo reads a file

T.81 says nothing about a file that breaks its rules, and libjpeg-turbo goes on with most of them. Browsers show what it makes of such a file, so this is a decoder of its own beside the one of the text: with the
order in which libjpeg-turbo looks at things, what it passes over, and what it refuses. It follows version 3.2.2.

Behind the last byte of a file it reads the marker of the end, `FF D9`, again and again. That is what its own programs do; a browser waits there for more data, and so `Manner` says what happens then, and the few things
that another version or another program does otherwise.
-/

namespace Images.Jpeg.Libjpeg

open Images.Gen.Jpeg

/-- Why libjpeg-turbo refuses a file. -/
inductive Refusal where
  /-- The file does not begin with the marker of an image, or it has a second one. -/
  | start
  /-- It ends before the first scan. -/
  | noScan
  /-- A segment has another length than its content, or a number that is not allowed there. -/
  | segment (marker : Nat)
  /-- A marker that libjpeg-turbo doesn't know or can't decode, a second frame, a scan before the frame, or one too many. -/
  | marker (marker : Nat)
  /-- An image without columns or lines, one of more than 65500 of them, or with more than ten components. -/
  | size
  /-- A number of bits that it has no decoder for. -/
  | precision
  /-- Sampling factors that are 0 or above 4, that do not divide the largest ones, or that make a unit of more than ten blocks. -/
  | sampling
  /-- A component that the frame does not have, or the same one twice. -/
  | component
  /-- A table that is not there, or Huffman codes that cannot be. -/
  | table
  /-- Numbers of a scan that no scan of its process has. -/
  | scan
  /-- Lossless frames with the arithmetic coder, or whose colors would have to be converted. -/
  | lossless
  /-- A component of a lossless frame that no scan has. -/
  | missing
  /-- A DC coefficient that needs more than 32 bits. -/
  | coefficient
  /-- The data end, and whoever reads them waits for more. The arithmetic coder can't, and gives up. -/
  | cut
  | cutInside
  | limit (which : Limit)
deriving Repr, DecidableEq

/-- A Huffman table to decode with. -/
structure Codes where
  /-- For the next eight bits the length of the code times 256 with what it stands for, and 0 for a longer one. -/
  short : Array Nat
  /-- For each length the largest code, or -1, and what has to be added to a code for its place in `symbols`. -/
  most : Array Int
  offset : Array Int
  symbols : Array Nat
deriving Inhabited

/-- A component of the frame. -/
structure Part where
  header : FrameComponent
  /-- How many blocks, or samples of a lossless frame, it has in a row, and how many rows. -/
  columns : Nat := 0
  rows : Nat := 0
  /-- How many there is room for, in whole units. -/
  across : Nat := 0
  down : Nat := 0
  /-- The steps of its quantization row by row, of the table that was there when its first scan began. -/
  steps : Option ByteArray := none
  /-- For a lossless frame the sample that stands in a row without data, half of the range once a scan has the component, how far its samples are shifted when they are shown, and whether its next row is predicted from the
  left alone. -/
  start : Nat := 0
  shift : Nat := 0
  isFirst : Bool := true
  /-- The lowest bit that is known of each coefficient, -1 where no scan had it: now, and before the last scan. -/
  known : Array Int := .replicate 64 (-1)
  before : Array Int := .replicate 64 0
deriving Inhabited

/-- What one row of units has. -/
structure Strip where
  /-- Of each component its samples, line after line, each line as long as all of its blocks. -/
  bands : Array Band
  /-- Whether no data came for it, so that all of its lines are the same. -/
  isBlank : Bool
deriving Inhabited

/-- What is shown of an image while its scans come (`Images.Jpeg.Libjpeg.Reader.advance`). -/
structure Page where
  /-- A strip for which no data came, and a line of it. -/
  blank : Strip
  plain : ByteArray
  /-- The first scan whose lines are made, for those of the scans before it are covered again, and how many scans are too many. -/
  least : Nat := 0
  most : Nat := 100
  /-- The scan with which every component has something, 0 before it. -/
  first : Nat := 0
  /-- The scan that is shown, 0 at first, whether it isn't through, and its next row of units. -/
  pass : Nat := 0
  isOpen : Bool := false
  row : Nat := 0
  /-- Whether that row was asked for and wasn't there, and whether nothing more is shown. -/
  isAsked : Bool := false
  isOver : Bool := false
  /-- The components as they were when this scan was begun to be shown, which says what was known of their coefficients, the number of scans by then, and whether coefficients are guessed. -/
  parts : Array Part := #[]
  scans : Nat := 0
  hasGuesses : Bool := false
  /-- The last strip of it. -/
  above : Strip := default
  /-- The lines of the image from the topmost one on, as many as have been shown. -/
  lines : Array ByteArray := #[]
deriving Inhabited

/-- What the program does that has libjpeg-turbo, and which version it is. -/
structure Manner where
  /-- Whether it waits at the end of the data, and doesn't put the marker of the end there. -/
  waits : Bool := false
  /-- Whether it is built with the arithmetic coder. Without it the segment for that is passed over like a comment. -/
  hasArithmetic : Bool := true
  /-- Whether a marker that nobody knows is passed over and no error. -/
  passesOver : Bool := false
  /-- Whether it is version 2.1.5: the rows and columns at the edge that stand for those outside are other ones where coefficients are guessed, and a second frame is an error only behind the first bytes of its header. -/
  isOld : Bool := false
deriving Inhabited

structure Reader where
  data : ByteArray
  next : Nat := 0
  limits : Limits := {}
  manner : Manner := {}
  /-- A marker that has been read and that nobody has looked at yet, or 0. -/
  unread : Nat := 0
  hasStart : Bool := false
  isAtEnd : Bool := false
  /-- The byte of the marker of the frame, or 0. -/
  frame : Nat := 0
  width : Nat := 0
  height : Nat := 0
  precision : Nat := 0
  parts : Array Part := #[]
  /-- The steps of the four tables, each with 16 bits, row by row. -/
  quantization : Array (Option ByteArray) := .replicate 4 none
  dc : Array (Option Huffman) := .replicate 4 none
  ac : Array (Option Huffman) := .replicate 4 none
  /-- The bounds of the arithmetic coder, of which there are 16 of each kind here and not 4. -/
  conditions : Array Conditions := .replicate 16 {}
  interval : Nat := 0
  hasJfif : Bool := false
  /-- The number that Adobe's segment has for the colors. -/
  adobe : Option Nat := none
  /-- What the components are. The first scan decides it, and no segment behind it changes that. -/
  colors : Colors := .unknown
  /-- The segments for applications with the numbers 1 and 2 in front of the first scan: the number, where its data begin, and where they end. -/
  saved : Array (Nat × Nat × Nat) := #[]
  /-- Whether bytes were passed over since the last marker, and whether there was a warning that the data are damaged. -/
  hasPassed : Bool := false
  isDamaged : Bool := false
  /-- The same by the last time when somebody looked: behind each row of units and in front of each scan. -/
  wasDamaged : Bool := false
  /-- Whether the unit is read by the faster of two decoders for sequential frames, which says nothing of a wrong code, and reads the data in other portions. It wants much more of them than a unit can have, and no restart markers. -/
  isFast : Bool := false
  /-- How many scans have begun, and the last one: its components with the numbers of their tables. -/
  scans : Nat := 0
  members : Array (Nat × Nat × Nat) := #[]
  Ss : Nat := 0
  Se : Nat := 0
  Ah : Nat := 0
  Al : Nat := 0
  -- The coders.
  /-- Bits that are read already, the next one highest, and how many. -/
  bits : UInt64 := 0
  left : Nat := 0
  /-- Whether more bits were asked for than stand in front of a marker. -/
  isShort : Bool := false
  toRestart : Nat := 0
  restart : Nat := 0
  run : Nat := 0
  last : Array Int := #[]
  /-- The registers of the arithmetic coder. Fewer than 26 bits of `C` are used. -/
  A : UInt64 := 0
  C : UInt64 := 0
  CT : Int64 := 0
  /-- The states of all contexts: 64 for each of the 16 tables of DC differences, then 256 for each table of AC coefficients, and the one that stays. -/
  states : ByteArray := .empty
  contexts : Array Nat := #[]
  /-- The coefficients of all components, or the samples of a lossless frame. -/
  numbers : Numbers := {}
  /-- The last row of units in which a scan had all of its bits. -/
  lastWhole : Nat := 0
  /-- How many rows of units of the image the last scan has gone through. -/
  finished : Nat := 0
  /-- The coefficients of the block that are not 0 since this scan. -/
  fresh : List Nat := []
  /-- What is shown while the scans come, if that counts. -/
  page : Option Page := none
deriving Inhabited

abbrev R := EStateM Refusal Reader

namespace Reader

/-- A byte of the file, or of the markers of the end that stand behind it. -/
@[inline] def at_ (r : Reader) (i : Nat) : Nat := if h : i < r.data.size then r.data[i].toNat else if (i - r.data.size) % 2 = 0 then 0xFF else 0xD9

def isProgressive (r : Reader) : Bool := r.frame = 0xC2 || r.frame = 0xCA
def isLossless (r : Reader) : Bool := r.frame = 0xC3 || r.frame = 0xCB
def isArithmetic (r : Reader) : Bool := 0xC9 ≤ r.frame
def headers (r : Reader) : Array FrameComponent := r.parts.map (·.header)
/-- How many samples a block has in a row. -/
def side (r : Reader) : Nat := if r.isLossless then 1 else 8
/-- How many units the image has in a row, and how many rows, when each has blocks of all components. -/
def across (r : Reader) : Nat := overUp r.width (mostH r.headers * r.side)
def down (r : Reader) : Nat := overUp r.height (mostV r.headers * r.side)
def hasManyScans (r : Reader) (first : Nat) : Bool := first < r.parts.size || r.isProgressive

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdapimin.c#L144-L220
/-- What the components of a file are by what has been read so far: by JFIF's segment, by the number that Adobe's has, and without both by the identifiers. T.872 says the same of Adobe's segment (§6.5.3). -/
def colorsNow (r : Reader) : Colors :=
  match r.parts.toList.map (·.header.C), r.adobe with
  | [_], _ => .gray
  | [a, b, c], adobe =>
    if r.hasJfif then .ycc
    else match adobe with
      | some 0 => .rgb
      | some _ => .ycc
      | none => if r.isLossless || (a, b, c) = (82, 71, 66) then .rgb else .ycc
  | [_, _, _, _], none | [_, _, _, _], some 0 => .cmyk
  | [_, _, _, _], some _ => .ycck
  | _, _ => .unknown

end Reader

/-- Whether more was read than there is, for a reader that waits then. -/
@[inline] def Reader.isCut (r : Reader) : Bool := r.manner.waits && r.data.size < r.next

/-- Stop where that is so. -/
@[inline] def orWait : R Unit := do if (← get).isCut then throw .cut

def byte : R Nat := do
  let v ← modifyGet fun r => (r.at_ r.next, { r with next := r.next + 1 })
  orWait
  return v
def two : R Nat := do return (← byte) * 256 + (← byte)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L890-L934
/-- The next marker, wherever it is. What stands in front of it is passed over. -/
def nextMarker : R Unit := do
  modify fun r =>
    let (next, unread, hasPassed) := go r (r.data.size + 4 - min r.next r.data.size) r.next false r.hasPassed
    { r with next, unread, hasPassed }
  orWait
  -- Only with the marker there is a warning.
  modify fun r => { r with hasPassed := false, isDamaged := r.isDamaged || r.hasPassed }
where
  go (r : Reader) : Nat → Nat → Bool → Bool → Nat × Nat × Bool
    | 0, i, _, hasPassed => (i, 0xD9, hasPassed)
    | more + 1, i, isBehind, hasPassed =>
      let c := r.at_ i
      if c = 0xFF then go r more (i + 1) true hasPassed
      else if isBehind && c ≠ 0 then (i + 1, c, hasPassed)
      else go r more (i + 1) false true

/-! ## Segments -/

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L241-L305
def readFrame (marker : Nat) : R Unit := do
  let isSecond := (← get).frame ≠ 0
  if isSecond then
    -- Version 2.1.5 has no lossless frames.
    if !(← get).manner.isOld || marker = 0xC3 || marker = 0xCB then throw (.marker marker)
    modify fun r => { r with frame := marker }
  let length ← two
  let precision ← byte
  let height ← two
  let width ← two
  let count ← byte
  if isSecond then throw (.marker marker)
  if height = 0 || width = 0 || count = 0 then throw .size
  if length ≠ 8 + 3 * count then throw (.segment marker)
  let mut parts : Array Part := #[]
  for _ in [0:count] do
    let C ← byte
    let factors ← byte
    let Tq ← byte
    parts := parts.push { header := { C, H := factors / 16, V := factors % 16, Tq } }
  modify fun r => { r with frame := marker, precision, height, width, parts }

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L308-L386
def readScan : R Unit := do
  let r ← get
  if r.frame = 0 then throw (.marker 0xDA)
  let length ← two
  let count ← byte
  if length ≠ 2 * count + 6 || count = 0 || 4 < count then throw (.segment 0xDA)
  let mut members : Array (Nat × Nat × Nat) := #[]
  for _ in [0:count] do
    let C ← byte
    let tables ← byte
    -- Of several components with one identifier it is the first whose number is none of the places that this scan has filled already.
    let some i := (List.range (min r.parts.size 4)).find? fun i => (r.parts[i]!).header.C = C && members.size ≤ i | throw .component
    if members.any (·.1 = i) then throw .component
    members := members.push (i, tables / 16, tables % 16)
  let Ss ← byte
  -- This counts for what is shown by then, also when the data end here.
  modify fun r => { r with Ss }
  let Se ← byte
  let A ← byte
  modify fun r => { r with members, Se, Ah := A / 16, Al := A % 16, restart := 0, scans := r.scans + 1 }

/-- The tables of a segment, one after the other. `one` reads one of them, of so many bytes at most, and says how many it had. -/
def readTables (marker least : Nat) (one : Int → R Nat) : R Unit := do
  let mut length : Int := (← two) - 2
  for _ in [0:length.toNat] do
    if length < least then break
    length := length - (← one length)
  if length ≠ 0 then throw (.segment marker)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L437-L508
def readHuffman (length : Int) : R Nat := do
  let place ← byte
  let mut BITS : Array Nat := #[]
  for _ in [0:16] do BITS := BITS.push (← byte)
  let count : Nat := BITS.foldl (· + ·) 0
  if 256 < count || length - 17 < (count : Int) then throw .table
  let mut HUFFVAL : Array Nat := #[]
  for _ in [0:count] do HUFFVAL := HUFFVAL.push (← byte)
  let isAc := place / 16 % 2 = 1
  let i := if isAc then place - 16 else place
  if 4 ≤ i then throw (.segment 0xC4)
  modify fun r => if isAc then { r with ac := r.ac.set! i (some { BITS, HUFFVAL }) } else { r with dc := r.dc.set! i (some { BITS, HUFFVAL }) }
  return 17 + count

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L511-L566
def readQuantization (_ : Int) : R Nat := do
  let place ← byte
  if 4 ≤ place % 16 then throw (.segment 0xDB)
  let isWide := 16 ≤ place
  let mut steps : ByteArray := ⟨.replicate 128 0⟩
  for k in [0:64] do steps := setNumber steps (placeOf k) (← if isWide then two else byte).toUInt16
  modify fun r => { r with quantization := r.quantization.set! (place % 16) (some steps) }
  return if isWide then 129 else 65

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L391-L428
def readConditions (_ : Int) : R Nat := do
  let place ← byte
  let value ← byte
  if 32 ≤ place then throw (.segment 0xCC)
  if place < 16 && value / 16 < value % 16 then throw (.segment 0xCC)
  modify fun r => { r with conditions := r.conditions.modify (place % 16) fun own => if place < 16 then { own with L := value % 16, U := value / 16 } else { own with Kx := value } }
  return 2

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L605-L675
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L678-L706
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L709-L752
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L861-L878
/-- A segment that is passed over, or read for the colors. One whose length doesn't even count itself is never saved. -/
def readOther (marker : Nat) : R Unit := do
  let word ← two
  let length := word - 2
  modify fun r =>
    let begins (letters : List Nat) : Bool := (letters.zipIdx.all fun (c, i) => r.at_ (r.next + i) = c)
    let r := if marker = 0xE0 && 14 ≤ length && begins [0x4A, 0x46, 0x49, 0x46, 0] then { r with hasJfif := true } else r
    let r := if marker = 0xEE && 12 ≤ length && begins [0x41, 0x64, 0x6F, 0x62, 0x65] then { r with adobe := some (r.at_ (r.next + 11)) } else r
    let r := if r.scans = 0 && (marker = 0xE1 || marker = 0xE2) && 2 ≤ word then { r with saved := r.saved.push (marker - 0xE0, r.next, r.next + length) } else r
    { r with next := r.next + length }

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L937-L958
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L968-L1122
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L569-L590
/-- Read markers up to the next scan, whose header is read then, or to the end of the image. It answers whether there is a scan. -/
def toScan : R Bool := do
  for _ in [0:(← get).data.size + 4] do
    if (← get).unread = 0 then
      if (← get).hasStart then nextMarker
      else
        let (a, b) := (← byte, ← byte)
        if (a, b) ≠ (0xFF, 0xD8) then throw .start
        modify fun r => { r with unread := b }
    let marker := (← get).unread
    match marker with
    | 0xD8 => if (← get).hasStart then throw .start else modify fun r => { r with hasStart := true }
    | 0xC0 | 0xC1 | 0xC2 | 0xC3 | 0xC9 | 0xCA | 0xCB => readFrame marker
    | 0xDA =>
      readScan
      modify fun r => { r with unread := 0 }
      return true
    | 0xD9 =>
      modify fun r => { r with unread := 0, isAtEnd := true }
      return false
    | 0xCC => if (← get).manner.hasArithmetic then readTables marker 1 readConditions else readOther marker
    | 0xC4 => readTables marker 17 readHuffman
    | 0xDB => readTables marker 1 readQuantization
    | 0xDD =>
      if (← two) ≠ 4 then throw (.segment marker)
      let interval ← two
      modify fun r => { r with interval }
    | 0x01 => pure ()
    | _ =>
      if 0xD0 ≤ marker && marker ≤ 0xD7 then pure ()
      else if 0xE0 ≤ marker && marker ≤ 0xEF || marker = 0xFE || marker = 0xDC then readOther marker
      else
        let isKnown := 0xC0 ≤ marker && marker ≤ 0xCF
        if isKnown || !(← get).manner.passesOver then throw (.marker marker)
    modify fun r => { r with unread := 0 }
  throw .noScan

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L1137-L1164
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmarker.c#L1216-L1259
/-- Read the next restart marker. When it is another one, it's looked at which one it is: one that should have come before is passed over, one of the next two and any marker that is none for a restart waits until the
data come to it, and with any other one decoding goes on there. -/
def nextRestart : R Unit := do
  if (← get).unread = 0 then nextMarker
  let expected := (← get).restart
  if (← get).unread ≠ 0xD0 + expected then modify fun r => { r with isDamaged := true }
  for _ in [0:(← get).data.size + 4] do
    let marker := (← get).unread
    if marker = 0xD0 + expected then
      modify fun r => { r with unread := 0 }
      break
    else if marker < 0xC0 then nextMarker
    else if marker < 0xD0 || 0xD7 < marker then break
    else
      let ahead := (marker - 0xD0 + 8 - expected) % 8
      if ahead = 1 || ahead = 2 then break
      else if 6 ≤ ahead then nextMarker
      else
        modify fun r => { r with unread := 0 }
        break
  modify fun r => { r with restart := (expected + 1) % 8 }

end Images.Jpeg.Libjpeg
