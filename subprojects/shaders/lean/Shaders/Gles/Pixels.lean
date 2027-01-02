import Shaders.Gles.Gen.Tables
import Shaders.Gles.Number

/-!
# Rectangles of pixels

How pixels in memory become numbers (OpenGL ES 3.0, §3.7). A number in brackets is that of a sentence of OpenGL ES 3.0.
-/

namespace Shaders.Gles

/-- The parameters that say how pixels lie in memory, each with its value. They begin with those of table 3.1 [3.7/4, 8, 9; 3.7.1/1, 2, 5]. -/
abbrev PixelStore := List (Enumerant × Int)

def PixelStore.initial : PixelStore := Gen.unpackParameters.map fun (name, value, _) => (name, value)

def PixelStore.at (s : PixelStore) (name : Enumerant) : Int := (s.lookup name).getD 0

/-- Whether a parameter can have a value, by the last column of table 3.1. -/
def isInRange (range : String) (n : Int) : Bool := if range.startsWith "[0" then 0 ≤ n else (range.splitOn ",").contains (toString n)

/-- Bytes, with those of them that nobody has given: what a buffer object has, or the memory of the client. -/
structure Bytes where
  bytes : ByteArray := .empty
  /-- 1 for each byte that somebody has given. -/
  known : ByteArray := .empty
deriving Inhabited

def Bytes.size (b : Bytes) : Nat := b.bytes.size

/-- So many bytes that nobody has given. -/
def Bytes.unknown (n : Nat) : Bytes := let all : ByteArray := ⟨.replicate n 0⟩; { bytes := all, known := all }

def Bytes.of (b : ByteArray) : Bytes := { bytes := b, known := ⟨.replicate b.size 1⟩ }

/-- Put bytes into others from a place on. -/
def Bytes.put (b : Bytes) (first : Nat) (other : Bytes) (start count : Nat) : Bytes :=
  { bytes := other.bytes.copySlice start b.bytes first count, known := other.known.copySlice start b.known first count }

/-- The number that some bytes are, the lowest one first as on all machines that a browser runs on [3.7.2.1/18]; none if nobody has given one of them. -/
def Bytes.number? (b : Bytes) (first count : Nat) : Option Nat :=
  if (List.range count).all fun i => (b.known[first + i]?).getD 0 = 1 then some ((List.range count).foldr (fun i n => n * 256 + ((b.bytes[first + i]?).getD 0).toNat) 0) else none

/-- How the components of a pixel lie in one number: their bits from the highest one on, or with `_REV` from the lowest one [3.7.2.2/1, 15 to 23, 25, 26, 28, 29, 31 to 48]. -/
structure Packing where
  isReversed : Bool
  widths : List Nat
deriving DecidableEq, Repr

/-- The widths of the fields of a packed type are in its name. -/
def packingOf (type : Enumerant) : Option Packing := match type with
  | "UNSIGNED_SHORT_5_6_5" => some ⟨false, [5, 6, 5]⟩
  | "UNSIGNED_SHORT_4_4_4_4" => some ⟨false, [4, 4, 4, 4]⟩
  | "UNSIGNED_SHORT_5_5_5_1" => some ⟨false, [5, 5, 5, 1]⟩
  | "UNSIGNED_INT_2_10_10_10_REV" => some ⟨true, [10, 10, 10, 2]⟩
  | "UNSIGNED_INT_24_8" => some ⟨false, [24, 8]⟩
  | "UNSIGNED_INT_10F_11F_11F_REV" => some ⟨true, [11, 11, 10]⟩
  | "UNSIGNED_INT_5_9_9_9_REV" => some ⟨true, [9, 9, 9, 5]⟩
  | _ => none

/-- The fields of a number, the first component first [3.7.2.2/24, 27, 50, 51, 53]. -/
def Packing.fields (p : Packing) (n : Nat) : List Nat :=
  let all := p.widths.foldl (init := (([] : List Nat), 0)) fun (out, first) width => (out ++ [first], first + width)
  (p.widths.zip all.1).map fun (width, first) => n >>> (if p.isReversed then first else all.2 - first - width) % 2 ^ width

/-- How many bytes a datum of a type has (table 3.4) [3.7.2/5 to 7; 3.7.2.1/8]. -/
def bytesOfType (type : Enumerant) : Nat := match Gen.dataTypes.lookup type with
  | some "ubyte" | some "byte" => 1
  | some "ushort" | some "short" | some "half" => 2
  | some "uint" | some "int" | some "float" => 4
  | _ => 8

/-- What pixels in memory are: their format and type, with how many data one has. Of a packed type it is one [3.7.2.1/2, 3, 13; 3.7.2.2/54]. -/
structure PixelType where
  format : Enumerant
  type : Enumerant

/-- Its elements: `R`, `G`, `B`, `A`, `L` for a luminance, `D` and `S` for a depth and a stencil value. -/
def PixelType.elements (p : PixelType) : List Char := ((Gen.pixelFormats.lookup p.format).map (·.2)).getD []
def PixelType.isPacked (p : PixelType) : Bool := (packingOf p.type).isSome ∨ p.type = "FLOAT_32_UNSIGNED_INT_24_8_REV"
def PixelType.data (p : PixelType) : Nat := if p.isPacked then 1 else p.elements.length
def PixelType.isInteger (p : PixelType) : Bool := (Gen.pixelFormats.lookup p.format).any (·.1)

/-- Where pixels begin in memory, and how far it is from one row to the next and from one image to the next, all in bytes. -/
structure Lying where
  first : Nat
  row : Nat
  image : Nat

/-- How pixels lie in memory: each row has so many groups, and begins at a multiple of the alignment [3.7.2.1/19 to 27]; rows and pixels are left out in front of the first one [3.7.2.1/28 to 31], and in a volume
images [3.8.3/4 to 11]. `isVolume`: not so for a rectangle [3.8.3.2/66]. -/
def lying (s : PixelStore) (p : PixelType) (width height : Nat) (isVolume : Bool) : Lying :=
  let size := bytesOfType p.type
  let groups := if s.at "UNPACK_ROW_LENGTH" = 0 then width else (s.at "UNPACK_ROW_LENGTH").toNat
  let alignment := (s.at "UNPACK_ALIGNMENT").toNat
  let bytes := p.data * groups * size
  let row := if size ≥ alignment then bytes else (bytes + alignment - 1) / alignment * alignment
  let rows := if isVolume ∧ s.at "UNPACK_IMAGE_HEIGHT" ≠ 0 then (s.at "UNPACK_IMAGE_HEIGHT").toNat else height
  let image := row * rows
  { first := (if isVolume then (s.at "UNPACK_SKIP_IMAGES").toNat * image else 0) + (s.at "UNPACK_SKIP_ROWS").toNat * row + (s.at "UNPACK_SKIP_PIXELS").toNat * p.data * size, row, image }

/-- How many bytes from the first one on are read for so many pixels. -/
def Lying.length (l : Lying) (p : PixelType) (width height depth : Nat) : Nat :=
  if width = 0 ∨ height = 0 ∨ depth = 0 then 0 else l.first + (depth - 1) * l.image + (height - 1) * l.row + width * p.data * bytesOfType p.type

/-- The kind of a datum of a type that isn't packed: for a format with integers it is one, and else an integer is normalized [3.7.2.1/17; 3.7.2.3/1 to 6]. -/
private def kindOf (p : PixelType) : Kind := match p.type with
  | "HALF_FLOAT" | "FLOAT" => .float
  | type => if type.startsWith "UNSIGNED" then if p.isInteger then .unsignedInteger else .unsignedNormalized else if p.isInteger then .signedInteger else .signedNormalized

/-- The elements of a pixel, by their letters. -/
abbrev Group := List (Char × Number)

/-- The elements of the pixel that begins at a byte. [3.7.2/1, 2; 3.7.2.1/1 to 3] -/
def group (p : PixelType) (b : Bytes) (first : Nat) : Group :=
  let letters := p.elements
  let size := bytesOfType p.type
  let numbers : List Number := match packingOf p.type, p.type with
    | _, "FLOAT_32_UNSIGNED_INT_24_8_REV" =>
      -- A number of 32 bits, and in the next 32 a stencil value in the lowest 8 [3.7.2.2/2, 44 to 49].
      [((b.number? first 4).map (Number.ofBits .float 32)).getD .anything, ((b.number? (first + 4) 4).map fun n => Number.ofBits .unsignedInteger 8 (n % 256)).getD .anything]
    | some packing, type => match (b.number? first size).map packing.fields with
      | none => letters.map fun _ => .anything
      | some fields => match type, fields with
        -- [3.7.2.2/55 to 58]
        | "UNSIGNED_INT_10F_11F_11F_REV", fields => (packing.widths.zip fields).map fun (width, n) => .ofBits .float width n
        -- [3.7.2.2/59 to 69]
        | "UNSIGNED_INT_5_9_9_9_REV", [r, g, b, e] => [r, g, b].map fun m => let x := ofShared m e; .finite x x x
        | "UNSIGNED_INT_24_8", [depth, stencil] => [.ofBits .unsignedNormalized 24 depth, .ofBits .unsignedInteger 8 stencil]
        | _, fields => (packing.widths.zip fields).map fun (width, n) => .ofBits (if p.isInteger then .unsignedInteger else .unsignedNormalized) width n
    | none, _ => (List.range letters.length).map fun i =>
      ((b.number? (first + i * size) size).map (Number.ofBits (kindOf p) (8 * size))).getD .anything
  letters.zip numbers

/-- A group as red, green, blue and alpha: a luminance is all three of the colors [3.7.2.4/1 to 3], and what is missing is 0, or 1 for alpha [3.7.2.5/1 to 3]. That of a depth stays. -/
def Group.toRGBA (isInteger : Bool) (g : Group) : Group :=
  if (g.lookup 'D').isSome then g
  else
    let constant (n : Int) : Number := if isInteger then .integer n n n else .over n n n 1
    let color (c : Char) : Number := ((g.lookup c).orElse fun _ => g.lookup 'L').getD (constant 0)
    [('R', color 'R'), ('G', color 'G'), ('B', color 'B'), ('A', (g.lookup 'A').getD (constant 1))]

/-- The pixels of a rectangle or a volume in the order of their places: along the rows, then the rows, then the images [3.7.2.1/19, 20, 31; 3.8.3.2/32 to 39]. -/
def groups (s : PixelStore) (p : PixelType) (width height depth : Nat) (isVolume : Bool) (b : Bytes) (start : Nat) : Array Group :=
  let l := lying s p width height isVolume
  let size := p.data * bytesOfType p.type
  .ofFn fun (i : Fin (width * height * depth)) =>
    let (x, y, z) := (i.val % width, i.val / width % height, i.val / (width * height))
    (group p b (start + l.first + z * l.image + y * l.row + x * size)).toRGBA p.isInteger

end Shaders.Gles
