import Images.Bmp.Encode
import Images.Gen.Ico.Resources

/-!
# Icon and cursor files (Microsoft's pages on resource files)

A file has a directory, an entry for each of its pictures, and the pictures: the same one in several sizes. Microsoft's pages describe the group that stands in the resources of a program, "whose format closely resembles" that of a file
(*Resource File Formats*). In a file an entry has in the place of the number of a resource where the picture is, with four bytes, and a cursor has its hot spot in the place of planes and bits. Those pages don't say this (`docs/open-points.md`); every
reader does it.

`read` gives the entries, `File.bytes` what one of them has, and `picture` its picture: a bitmap whose rows a mask follows, or a PNG file.
-/

namespace Images.Ico

open Raster
open Images.Gen.Ico

/-- What a file is for: the number in its header. -/
inductive Kind where
  | icon
  | cursor
deriving Repr, DecidableEq, Inhabited

/-- By the page on *NEWHEADER*. -/
def Kind.number : Kind → Nat
  | .icon => RES_ICON
  | .cursor => RES_CURSOR

/-- An entry of the directory: 16 bytes. -/
structure Entry where
  /-- The size of the picture and how many colors it has, as the entry says it. -/
  size : ICONRESDIR
  /-- How many planes of colors, or for a cursor the column of its hot spot. -/
  planes : Nat
  /-- How many bits a pixel has, or for a cursor the row of its hot spot. -/
  bitCount : Nat
  bytesInRes : Nat
  /-- Where the picture begins in the file. -/
  imageOffset : Nat
deriving Repr, DecidableEq, Inhabited

/-- How many bytes an entry has. -/
def entrySize : Nat := ICONRESDIR.size + 2 + 2 + 4 + 4

def Entry.layout : Layout .own Entry :=
  .map (.pair ICONRESDIR.layout <| .pair (.little 2) <| .pair (.little 2) <| .pair (.little 4) <| .little 4)
    (fun (size, planes, bitCount, bytesInRes, imageOffset) => ⟨size, planes, bitCount, bytesInRes, imageOffset⟩) fun x => (x.size, x.planes, x.bitCount, x.bytesInRes, x.imageOffset)

/-- A width or a height of an entry: "The value 0 is accepted as representing a width of 256." (*ICONRESDIR*) -/
def sideOf (byte : Nat) : Nat := if byte = 0 then 256 else byte

/-- A file: its directory, and all of its bytes, for several entries can have the same ones. -/
structure File where
  kind : Kind
  entries : Array Entry
  data : ByteArray
deriving Repr, Inhabited

/-- The bytes of an entry, as far as the file has them. -/
def File.bytes (f : File) (e : Entry) : ByteArray := f.data.extract e.imageOffset (e.imageOffset + e.bytesInRes)

/-- What is wrong with a file, so that nobody can say what is in it. -/
inductive Unreadable where
  /-- It does not begin with 0 and 1 or 2. -/
  | noIcon
  /-- It has no entry, or ends within its directory. -/
  | directory
deriving Repr, DecidableEq

/-- The directory of a file. "One or more `RESDIR` structures immediately follow the `NEWHEADER` structure" (*NEWHEADER*). -/
def read (data : ByteArray) : Except Unreadable File := do
  let some (header, i) := NEWHEADER.layout.read data 0 data.size | throw .noIcon
  let some kind := [Kind.icon, .cursor].find? (·.number = header.resType) | throw .noIcon
  if header.reserved ≠ 0 then throw .noIcon
  let some (entries, _) := (Layout.array header.resCount Entry.layout).read data i data.size | throw .directory
  if entries.isEmpty then throw .directory
  return { kind, entries, data }

/-- The hot spot of an entry in a cursor file. -/
def File.hotSpot? (f : File) (i : Nat) : Option (Nat × Nat) := if f.kind = .cursor then f.entries[i]?.map fun e => (e.planes, e.bitCount) else none

/-! ## Pictures -/

/-- Why an entry has no picture. -/
inductive Stop where
  | bitmap (why : Bmp.Stop)
  /-- What stands where a PNG file should be is none, or is beyond a limit. -/
  | png
deriving Repr, DecidableEq

/-- Whether the bytes of an entry are a PNG file: "Since Windows Vista" they can be one (*Resource File Formats*). They begin with its signature then. -/
def isPng (data : ByteArray) : Bool := data.extract 0 8 = ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩

/-- A header with half of its height: that of an entry counts the rows of the mask, too, which are as many as those of the picture. An entry has a `BITMAPINFO`, and so none has the header of a `BITMAPCOREINFO`. -/
def halved? : Bmp.Header → Option Bmp.Header
  | .info own => some (.info { own with biHeight := own.biHeight.tdiv 2 })
  | .v4 own => some (.v4 { own with bV4Height := own.bV4Height.tdiv 2 })
  | .v5 own => some (.v5 { own with bV5Height := own.bV5Height.tdiv 2 })
  | .core _ => none

/-- A bitmap of an entry, and what stands behind its rows or runs: "Each image is stored in a `BITMAPINFO` structure followed by the color device-independent bitmap (DIB) bits of the icon's XOR mask. The monochrome DIB bits of the AND mask follow the
color DIB bits." (*Resource File Formats*) -/
def bitmapOf (data : ByteArray) : Except Bmp.Stop (Bmp.Bitmap × ByteArray) := do
  let (header, masks, table, start) ← (Bmp.beginning data 0).mapError .file
  let some half := halved? header | throw (.file (.header header.saysSize))
  let b : Bmp.Bitmap := { header := half, masks, table, bits := data.extract start data.size }
  if b.height = 0 then throw (.file .empty)
  -- The header can say the size of both parts, of one, or 0. The rows or runs say where the mask begins.
  return (b, data.extract (half.stop data start) data.size)

/-- Whether a pixel has the bit of the mask, which leaves what is behind it as it is. Where the mask is not there, it has none. -/
def isMasked (b : Bmp.Bitmap) (mask : ByteArray) (x y : Nat) : Bool := Bmp.pixelAt? mask (b.rowOf y * Bmp.strideOf b.width 1) 1 x = some 1

/-- The picture of an entry, from its bytes. A pixel whose bit in the mask is 1 is transparent, whatever its color is, though by the names of the two masks one that isn't black would turn the screen around. With 32 bits the highest byte of a pixel is its alpha value, and a header can have a mask for these; the mask of the entry counts only when all of them are
0. Microsoft's pages don't say either (`docs/open-points.md`). -/
def picture (data : ByteArray) (limits : Limits := Bmp.usual) : Except Stop Bmp.Picture := do
  if isPng data then
    let some p := Bmp.ofPng data limits | throw .png
    return p
  let (b, mask) ← (bitmapOf data).mapError .bitmap
  let isPlain := b.header.bitCount = 32 && b.header.compression? = some .BI_RGB
  let hasAlpha := isPlain || b.masks.any (·.alpha ≠ 0)
  let b := if isPlain then { b with masks := some { red := 0xff0000, green := 0xff00, blue := 0xff, alpha := 0xff000000 } } else b
  let p ← (b.picture limits).mapError .bitmap
  let usesMask := !(hasAlpha && p.pixels.any (· >>> 24 ≠ 0))
  if !usesMask then return p
  -- A pixel that the file says nothing of stays transparent, and one whose alpha value is 0 as all others becomes opaque.
  let seen (i : Nat) (pixel : UInt32) : UInt32 :=
    let (x, y) := (i % p.width, i / p.width)
    if isMasked b mask x y then 0 else if hasAlpha && (b.color? x y).isSome then pixel ||| 0xff000000 else pixel
  return { p with pixels := p.pixels.mapIdx seen }

/-! ## Rules -/

/-- What an entry breaks of the pages, by its place in the directory. -/
inductive Problem where
  /-- How many colors the picture has is none that an entry can say: "Acceptable values are 2, 8, and 16." (*ICONRESDIR*) 0 leaves it to the numbers of planes and bits. -/
  | colorCount (entry count : Nat)
  /-- The last byte in front of the planes "must be set to the same value as that of the reserved field in the icon file header" (*ICONRESDIR*), which is 0. -/
  | reserved (entry : Nat)
  /-- The file ends before the bytes of the entry do, or they begin within the directory. -/
  | place (entry : Nat)
  /-- The picture has another size than the entry says (*ICONRESDIR*). -/
  | size (entry : Nat)
  /-- There is no picture: why. -/
  | picture (entry : Nat) (why : Stop)
  /-- The entry says fewer bytes than its pixels and the mask behind them have: they are "the size of the resource, in bytes" (*RESDIR*). -/
  | cut (entry : Nat)
deriving Repr, DecidableEq

/-- Everything in which a file breaks a rule. -/
def File.problems (f : File) (limits : Limits := Bmp.usual) : List Problem :=
  let ask (isRight : Bool) (p : Problem) : List Problem := if isRight then [] else [p]
  f.entries.toList.zipIdx.flatMap fun (e, i) =>
    ask (f.kind = .cursor || [0, 2, 8, 16].contains e.size.colorCount) (.colorCount i e.size.colorCount) ++ ask (e.size.reserved = 0) (.reserved i) ++
      ask (NEWHEADER.size + f.entries.size * entrySize ≤ e.imageOffset && e.imageOffset + e.bytesInRes ≤ f.data.size) (.place i) ++
      match picture (f.bytes e) limits with
      | .ok p => ask (p.width = sideOf e.size.width && p.height = sideOf e.size.height) (.size i) ++ ask (match bitmapOf (f.bytes e) with
          | .ok (b, mask) => isPng (f.bytes e) || Bmp.strideOf b.width 1 * b.height ≤ mask.size
          | .error _ => true) (.cut i)
      | .error why => [.picture i why]

/-! ## Writing -/

/-- The bytes of a bitmap with its mask for an entry, whose pixels are transparent where they have no alpha: with 32 bits, or with a table when there are few enough colors. -/
def entryBytes (p : Bmp.Picture) (bits : Nat := 32) : Option ByteArray := do
  let masks : Bmp.Masks := { red := 0xff0000, green := 0xff00, blue := 0xff, alpha := 0xff000000 }
  let b ← if bits = 32 then p.bitmap? { kind := .v4, bits, compression := .BI_BITFIELDS, masks } else p.bitmap? { bits }
  let mask := (List.range p.height).foldl (init := ByteArray.empty) fun out y =>
    out ++ Bmp.rowBytes 1 ((List.range p.width).map fun x => if p.pixels[(p.height - 1 - y) * p.width + x]! >>> 24 = 0 then 1 else 0)
  -- The first of the headers, twice as high, and the alpha values in the highest bytes.
  let header : Bmp.Header := .info { (default : Gen.Bmp.BITMAPINFOHEADER) with biWidth := p.width, biHeight := 2 * p.height, biBitCount := bits }
  return ({ header, table := b.table, bits := b.bits ++ mask } : Bmp.Bitmap).dib

/-- A file of pictures, each with its hot spot if it is a cursor. None when there is no picture, one is wider or higher than 256 pixels, or there are too many. -/
def write (kind : Kind) (pictures : List (Bmp.Picture × Nat × Nat)) (bits : Nat := 32) : Option ByteArray := do
  let parts ← pictures.mapM fun (p, _) => do
    guard (1 ≤ p.width && p.width ≤ 256 && 1 ≤ p.height && p.height ≤ 256)
    entryBytes p bits
  guard (!parts.isEmpty)
  let start := NEWHEADER.size + parts.length * entrySize
  let (entries, _) := (pictures.zip parts).foldl (init := (#[], start)) fun (out, at_) ((p, x, y), bytes) =>
    let (planes, bitCount) := if kind = .cursor then (x, y) else (1, bits)
    (out.push { size := { width := p.width % 256, height := p.height % 256, colorCount := if bits < 8 then 2 ^ bits else 0, reserved := 0 }, planes, bitCount, bytesInRes := bytes.size, imageOffset := at_ : Entry }, at_ + bytes.size)
  let header : NEWHEADER := { reserved := 0, resType := kind.number, resCount := parts.length }
  let directory := Layout.pair NEWHEADER.layout (.array parts.length Entry.layout)
  guard (directory.fits (header, entries))
  return parts.foldl (· ++ ·) (directory.write (header, entries))

end Images.Ico
