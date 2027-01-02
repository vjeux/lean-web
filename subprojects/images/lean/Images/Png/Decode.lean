import Compression.Zlib
import Images.Limits
import Images.Png.Datastream
import Images.Png.ScanlinesLaws

/-!
# The image of a datastream (PNG 3 §4.6.4, §10, §11.2.3, §13.8)

"The sequence of filtered scanlines is compressed and the resulting data stream is split into IDAT chunks. The concatenation of the contents of all the IDAT
chunks makes up a zlib datastream. This datastream decompresses to filtered image data." (§10.2) So the way back is `Zlib.decode`, then
`Header.reconstruct`.
-/

namespace Images.Png

open Compression (Zlib.Error Zlib.decode)
open Images.Gen.Png

/-- What can be wrong with image data. "Errors in compressed chunks ( IDAT, zTXt, iTXt, iCCP) could lead to buffer overruns. Implementors of
deflate decompressors should guard against this possibility." (§13.1) Here an error ends the output, and nothing is read outside of the bytes. -/
inductive DataProblem where
  /-- "Deflate-compressed datastreams within PNG are stored in the zlib format, which has the structure:" (§10.1) and this is none. "PNG compression method 0 is deflate compression
  with a sliding window (which is an upper bound on the distances appearing in the deflate stream) of at most 32768 bytes." (§10.1) "The additional flags shall not specify a preset
  dictionary." (§10.1) -/
  | compressed (error : Zlib.Error)
  /-- The compressed data end before the zlib datastream does. -/
  | needsInput
  /-- The zlib datastream has fewer bytes than the image. -/
  | tooShort
  /-- It has more. -/
  | tooLong
  /-- "an invalid value for a row filter" (§13.1). -/
  | filterType (number : Nat)
  /-- "Some images have unused trailing bytes at the end of the final IDAT chunk. This could happen when an entire buffer is stored rather than just the portion of
  the buffer which is used. This is undesirable. Preferably, an encoder would not include these unused bytes. If it must, setting the bytes to zero will prevent
  accidental data sharing. A decoder should ignore these trailing bytes." (§11.2.3) -/
  | unusedBytes
  /-- "In that case, any out-of-range pixel value found in the image data is an error." (§11.2.2) That is of an image with a palette: "Encoders creating indexed-color PNG must not
  insert index values greater than the actual length of the palette table; to do so is an error, and decoders will vary in their handling of this error." (§4.4.2) A decoder goes
  on, since such a pixel is opaque black (`Image.colorOf`). -/
  | indexBeyondPalette
deriving Repr, DecidableEq

/-- How many bytes the filtered scanlines of an image have, each with the byte for its filter type. -/
def Header.filteredSize (h : Header) : Nat := ((h.passes.map h.reduced).map fun r => r.rows * (r.rowBytes + 1)).sum

/-- The scanlines of compressed image data, as many as there are, whether they are all, and what is wrong. "The compression technique used in this specification does
not require the entire compressed datastream to be available before decompression can start. Display can therefore commence before the entire decompressed
datastream is available." (§13.8) No more is decompressed than the image has. "The check value stored at the end of the zlib datastream is calculated on the
uncompressed data represented by the datastream." (§10.1) Another one is a problem that comes after all of the image. "The zlib compression method number is not the same as the PNG compression method number in the IHDR chunk." (§10.1)
That is 0, and this one is `zlibMethod`. -/
def Header.decompress (h : Header) (data : ByteArray) : ByteArray × Bool × List DataProblem :=
  let inflated := Zlib.decode data { output := some h.filteredSize }
  let (scanlines, ended) := h.reconstruct inflated.output
  let ofStream := match inflated.ended with
    | .done => if inflated.used < data.size then [.unusedBytes] else []
    | .needsInput => [.needsInput]
    | .error e => [.compressed e]
    | .limit _ => [.tooLong]
  match ended with
  | .done => (scanlines, true, ofStream)
  | .filterType number => (scanlines, false, .filterType number :: ofStream)
  | .needsInput => (scanlines, false, ofStream ++ if inflated.ended = .done then [.tooShort] else [])

/-- An image, and how much of it there is. -/
structure Decoded where
  image : Image
  /-- Whether all scanlines are there. `Header.isThere` says of a pixel whether its scanline is. -/
  isWhole : Bool
  problems : List DataProblem

/-- The pixel that stands in a place while an image arrives, if one does: of those whose rectangles cover it the one that came last. "When receiving images over slow
transmission links, viewers can improve perceived performance by displaying interlaced images progressively. This means that as each reduced image is received, an
approximation to the complete image is displayed based on the data received so far. One simple yet pleasing effect can be obtained by expanding each received pixel to fill
a rectangle covering the yet-to-be-transmitted pixel positions below and to the right of the received pixel." (§13.10) "The function visit(row,column,height,width) obtains
the next transmitted pixel and paints a rectangle of the specified height and width, whose upper-left corner is at the specified row and column, using the color indicated by
the pixel. Note that row and column are measured from 0,0 at the upper left corner." (§13.10) `images_fade_in` holds this to that function. -/
def Header.standIn? (h : Header) (scanlines : ByteArray) (x y : Nat) : Option (Nat × Nat) :=
  h.passes.reverse.findSome? fun p =>
    let (i, j) := (x % p.columnStep, y % p.rowStep)
    let (column, row) := (x - i + p.column, y - j + p.row)
    if p.column ≤ i && p.row ≤ j && h.isThere scanlines column row then some (column, row) else none

/-- What an image shows in a place, as far as it has come. "If the viewer is merging the received image with a background image, it may be more convenient just
to paint the received pixel positions (the visit() function sets only the pixel at the specified row and column, not the whole rectangle)." (§13.10) That would be `Header.isThere`, and no
browser does it. -/
def Decoded.shown (d : Decoded) (x y : Nat) : Option Pixel :=
  if d.isWhole then some (d.image.pixel x y) else (d.image.header.standIn? d.image.scanlines x y).map fun (column, row) => d.image.pixel column row

/-- The first chunk that a function finds something in. -/
def Reading.find? {α : Type} (r : Reading) (f : ChunkData → Option α) : Option α := r.chunks.findSome? f

/-- The colors of a palette, when a chunk has them. -/
def colorsIn : ChunkData → Option (Array PLTE.Entry)
  | .PLTE x => some x.entries
  | _ => none

/-- What is transparent. -/
def transparencyIn : ChunkData → Option tRNS
  | .tRNS x => some x
  | _ => none

/-- The compressed data of the image. -/
def imageDataIn : ChunkData → Option ByteArray
  | .IDAT x => some x.imageData
  | _ => none

/-- The header of the image, and none for one that is beyond the limits. -/
def Reading.header? (r : Reading) (limits : Limits := {}) : Option Header :=
  (r.known.bind fun known => headerOf known.header).filter fun header => (limits.beyond? header.width header.height).isNone

/-- The limit that the image is beyond, by what its header says and how many frames there shall be. -/
def Reading.beyond? (r : Reading) (limits : Limits) : Option Limit := do
  let header ← r.header?
  limits.beyond? header.width header.height ((r.find? fun | .acTL x => some x.num_frames | _ => none).getD 0)

/-- An image with the palette and the transparency of the datastream. -/
def Reading.imageOf (r : Reading) (header : Header) (scanlines : ByteArray) : Image where
  header
  palette := (r.find? colorsIn).getD #[]
  transparency := r.find? transparencyIn
  scanlines

/-- Whether a pixel that is there has an index that the palette has no color for. -/
def Image.hasIndexBeyond (image : Image) : Bool :=
  let h := image.header
  -- With a color for each index of the bit depth there is none.
  h.type = .indexedColor && image.palette.size < 2 ^ h.bitDepth && (List.range h.height).any fun y => (List.range h.width).any fun x =>
    h.isThere image.scanlines x y && image.palette.size ≤ h.sample image.scanlines x y 0

/-- The image of a datastream with this header and these compressed data. -/
def Reading.decode (r : Reading) (header : Header) (data : ByteArray) : Decoded :=
  let (scanlines, isWhole, problems) := header.decompress data
  let image := r.imageOf header scanlines
  { image, isWhole, problems := if image.hasIndexBeyond then .indexBeyondPalette :: problems else problems }

/-- The static image, once its image data have begun: "All PNG images contain a single static image." (§4.1) "APNG is backwards-compatible with earlier versions of PNG; a
non-animated PNG decoder will ignore the ancillary APNG-specific chunks and display the static image." (§4.9) Only "a text-extraction program can ignore the absence of IDAT" (§13.1). -/
def Reading.static? (r : Reading) (limits : Limits := {}) : Option Decoded := do
  let header ← r.header? limits
  return r.decode header (← r.find? imageDataIn)

/-! ## The size of an image -/

theorem size_reconRow {type : FilterType} {pixelBytes rowBytes : Nat} {isFirst : Bool} {data : ByteArray} (more i start : Nat) (out : ByteArray) :
    (reconRow type pixelBytes rowBytes isFirst data more i start out).size = out.size + more := by
  induction more generalizing i start out with
  | zero => rfl
  | succ more ih => rw [reconRow]; dsimp only; rw [ih, ByteArray.size_push]; omega

theorem size_reconRows {pixelBytes rowBytes : Nat} {data : ByteArray} (rows : Nat) (isFirst : Bool) (start : Nat) (out : ByteArray) {all : ByteArray}
    {next : Nat} (h : reconRows pixelBytes rowBytes data rows isFirst start out = (all, .done, next)) : all.size = out.size + rows * rowBytes := by
  induction rows generalizing isFirst start out with
  | zero => cases h; rw [Nat.zero_mul]; rfl
  | succ rows ih =>
    rw [reconRows] at h
    split at h
    · split at h
      · cases h
      · rw [ih _ _ _ h, size_reconRow, Nat.succ_mul]; omega
    · cases h

theorem size_reconPasses {pixelBytes : Nat} {data : ByteArray} (passes : List Reduced) (start : Nat) (out : ByteArray) {all : ByteArray}
    (h : reconPasses pixelBytes data passes start out = (all, .done)) : all.size = out.size + (passes.map fun r => r.rows * r.rowBytes).sum := by
  induction passes generalizing start out with
  | nil => cases h; rfl
  | cons r rest ih =>
    rw [reconPasses] at h
    split at h
    · next hr => rw [ih _ _ h, size_reconRows _ _ _ _ hr, List.map_cons, List.sum_cons]; omega
    · next hn _ => cases h; exact (hn rfl).elim

/-- spec 066 FR17: a whole image has the size that its header says. -/
theorem Header.size_decompress (h : Header) (data : ByteArray) {scanlines : ByteArray} {problems : List DataProblem}
    (hd : h.decompress data = (scanlines, true, problems)) : scanlines.size = h.size := by
  unfold decompress at hd
  dsimp only at hd
  split at hd
  · next he =>
    cases hd
    have := size_reconPasses _ _ _ (Prod.ext rfl he : reconPasses _ _ _ _ _ = (_, .done))
    rw [List.map_map] at this
    exact this.trans (Nat.zero_add _)
  · cases hd
  · cases hd

end Images.Png
