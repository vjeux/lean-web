import Images.Browser.Film
import Images.Png.Animation

/-!
# The chunks of a PNG file, as the readers of browsers find them (spec 066 FR9, FR15)

What the three have in common: a file is a row of chunks, some of which are damaged or cut, and the image data are those of the chunks `IDAT` that stand beside each other (PNG 3 §5, §11.2.3). What a reader makes of a chunk is in its own module.
-/

namespace Images.Png.Browser

open Images.Gen.Png
open Images.Bmp (Picture argb)

deriving instance Inhabited for fcTL

/-- A chunk as it stands in the file. -/
structure Found where
  type : ByteArray
  /-- What of its data is there. -/
  data : ByteArray
  /-- How many bytes the file says that they are. -/
  length : Nat
  /-- Whether the sum behind them is there, and right. -/
  isWhole : Bool
  isRight : Bool
  /-- How many bytes the file has from its first one on. -/
  left : Nat := 0
deriving Inhabited

def nameOf (type : ByteArray) : String := String.ofList (type.toList.map fun b => Char.ofNat b.toNat)

/-- The chunks from a byte on, up to the one that the file ends in. -/
def chunksFrom (data : ByteArray) : (fuel i : Nat) → (out : Array Found) → Array Found
  | 0, _, out => out
  | fuel + 1, i, out =>
    if data.size < i + 8 then out else
      let length := Raster.bigEndian data i 4
      let type := data.extract (i + 4) (i + 8)
      let own := data.extract (i + 8) (i + 8 + length)
      let isWhole := i + 12 + length ≤ data.size
      let out := out.push { type, data := own, length, isWhole, isRight := isWhole && crcOf type own = Raster.bigEndian data (i + 8 + length) 4, left := data.size - i }
      if isWhole then chunksFrom data fuel (i + 12 + length) out else out

/-- What a file says of its colors, and what a reader keeps of it. Numbers are those of the chunks. -/
structure Said where
  header : Header
  palette : Option (Array (UInt8 × UInt8 × UInt8)) := none
  /-- Whether a chunk `PLTE` has been there for libpng (`PNG_HAVE_PLTE`), which 1.6.40 also says of one that it doesn't use. -/
  hasPalette : Bool := false
  /-- The bytes of `tRNS`. -/
  clear : Option ByteArray := none
  significant : Option ByteArray := none
  gamma : Option Nat := none
  /-- x and y of white, red, green and blue. -/
  points : Option (Array Nat) := none
  isSrgb : Bool := false
  /-- The four bytes of `cICP`. -/
  codes : Option ByteArray := none
  /-- The luminance of the brightest light of the picture, by `cLLI`, and that of the brightest one that its makers could see, by `mDCV`, in 10,000ths of cd/m². -/
  brightest : Option Nat := none
  brightestSeen : Option Nat := none
  /-- The ICC profile of `iCCP`, in Chromium and Firefox. -/
  profile? : Option ByteArray := none
  exif : Option ByteArray := none
  /-- How many frames and plays `acTL` has. -/
  animation : Option (Nat × Nat) := none
  /-- The frame that the image data are, if they are one. -/
  first : Option fcTL := none

def byteAt (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

/-- The header of a chunk `IHDR`, if this can be one. -/
def headerFrom (data : ByteArray) : Option Header := do
  let (x, _) ← IHDR.layout.read data 0 data.size
  headerOf x

def controlFrom (data : ByteArray) : Option fcTL := (fcTL.layout.read data 0 data.size).map (·.1)

/-- The colors of a palette, as many as there are whole ones. -/
def colorsFrom (data : ByteArray) (most : Nat := 256) : Array (UInt8 × UInt8 × UInt8) :=
  (Array.range (min most (data.size / 3))).map fun i => (data[3 * i]?.getD 0, data[3 * i + 1]?.getD 0, data[3 * i + 2]?.getD 0)

def numbersFrom (data : ByteArray) : Array Nat := (Array.range (data.size / 4)).map fun i => Raster.bigEndian data (4 * i) 4

/-- Whether a chunk is a critical one (PNG 3 §5.4). -/
def isCritical (type : ByteArray) : Bool := byteAt type 0 / 32 % 2 = 0

/-- How many bytes the numbers in `sBIT` are, and how large each can be. -/
def significantOf (h : Header) : Nat × Nat := if h.type = .indexedColor then (3, 8) else (h.channels, h.bitDepth)
def isSignificant (h : Header) (data : ByteArray) : Bool :=
  let (count, most) := significantOf h
  data.size = count && data.toList.all fun b => 0 < b && b.toNat ≤ most

/-- Whether a frame has pixels and lies in its image, as PNG 3 §11.3.6.2 asks. -/
def isInside (h : Header) (c : fcTL) : Bool := 0 < c.width && 0 < c.height && c.x_offset + c.width ≤ h.width && c.y_offset + c.height ≤ h.height

/-- Where the compressed profile begins: behind a name that has one byte and not more than `most`, a zero, and the method 0. -/
def profileAt? (most : Nat) (data : ByteArray) : Option Nat := do
  let k ← (List.range (most + 1)).find? fun i => data[i]? = some 0
  guard (0 < k && data[k + 1]? = some 0)
  return k + 2

/-! ## Image data -/

/-- Compressed data that stand in chunks beside each other: what was collected, which chunk comes behind them, and whether an error ends them (a wrong sum, or an end of the file). -/
structure Run where
  data : ByteArray := .empty
  /-- The same as it stands in each of them. -/
  chunks : List ByteArray := []
  next : Nat
  /-- The chunk whose sum is wrong, or that the file ends in, and how many bytes came before it. -/
  broken : Option Nat := none
  isCut : Bool := false
deriving Inhabited

/-- The chunks `IDAT` from one on. -/
def imageRun (chunks : Array Found) : (fuel i : Nat) → (out : Run) → Run
  | 0, _, out => out
  | fuel + 1, i, out => match chunks[i]? with
    | none => { out with isCut := true }
    | some c =>
      if nameOf c.type ≠ "IDAT" then { out with next := i } else
        let own := { out with data := out.data ++ c.data, chunks := out.chunks ++ [c.data], next := i + 1 }
        if c.isRight then imageRun chunks fuel (i + 1) own
        else { own with broken := some own.data.size, isCut := !c.isWhole }

/-- A file up to its image data. -/
structure Begun where
  header : Header
  chunks : Array Found
  /-- The first chunk with image data, and the place of these in the file. -/
  first : Nat
  start : Nat

/-- The header of a file, its chunks, and where its image data are; none where one of these is missing. -/
def begun? (data : ByteArray) : Option Begun := do
  guard (data.extract 0 8 = signature)
  let chunks := chunksFrom data (data.size / 12 + 1) 8 #[]
  let top ← chunks[0]?
  guard (nameOf top.type = "IHDR" && top.length = 13 && top.isRight)
  let header ← headerFrom top.data
  let first ← chunks.findIdx? fun c => nameOf c.type = "IDAT"
  return { header, chunks, first, start := ((chunks.toList.take first).drop 1).foldl (fun n c => n + 12 + c.length) (8 + 25 + 8) }

/-- The chunks between the header and the image data. -/
def Begun.front (own : Begun) : List Found := (own.chunks.toList.take own.first).drop 1

/-- The image data. -/
def Begun.run (own : Begun) : Run := imageRun own.chunks own.chunks.size own.first { next := own.first }

/-! ## Frames -/

/-- A frame as its chunks have it. -/
structure Found.Frame where
  control : fcTL
  run : Run
  /-- The place of its data in the file, and where they end in each of its chunks. -/
  start : Nat := 0
  ends : List Nat := []
deriving Inhabited

/-- The header for the image of a frame. -/
def sizedAs (h : Header) (c : fcTL) : Header := { h with width := c.width, height := c.height }

/-- What a chunk `acTL` says: how many frames, and how often they are played, 0 for without end. -/
def countsOf (c : Found) : Option (Nat × Nat) := do
  guard (nameOf c.type = "acTL" && c.length = 8 && c.isRight)
  let (count, plays) := (Raster.bigEndian c.data 0 4, Raster.bigEndian c.data 4 4)
  guard (count ≠ 0 && count < 2 ^ 31 && plays < 2 ^ 31)
  return (count, plays)

/-- For how many milliseconds a frame says that it is shown, without what is behind the point. "If the denominator is 0, it is to be treated as if it were 100" (PNG 3 §11.3.6.2). -/
def timeOf (c : fcTL) : Nat := if c.delay_den = 0 then 10 * c.delay_num else 1000 * c.delay_num / c.delay_den

end Images.Png.Browser
