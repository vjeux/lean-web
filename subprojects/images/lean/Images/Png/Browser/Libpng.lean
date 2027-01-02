/- Ported from libpng 1.6.59 and 1.6.40, and under their license, which is in `spec-data/libpng/1.6.59/LICENSE.md` and `spec-data/libpng/1.6.40/LICENSE.md`. -/
import Compression.Decoders.Inflate
import Compression.Zlib
import Images.Png.Browser.Chunks
import Raster.Color.Icc.Profile

/-!
# What libpng reads of a PNG file, in Firefox and WebKit (spec 066 FR9, FR15)

Firefox 162.0.2 has libpng 1.6.59, and WebKit at 89ba57fa the system's, 1.6.40 here: what they do with a chunk in front of the image data (`pngpread.c`, `pngrutil.c`), what they look at in an ICC profile (`png.c`, `pngrutil.c`), and how they take the image data apart.

The profile has to have the header and the table of tags that an image needs, but a wrong sum of its chunk or of its stream doesn't matter.

`png_process_IDAT_data` gives zlib room for one row of an image at a time, as long as some input is left. So a row whose call finds an error is lost with what is behind it, also when all of its bytes are right: a sum that is wrong
takes the last row along. And what zlib still has to give when the input is used up is lost, too.
-/

namespace Images.Png.Browser.Libpng

open Images.Gen.Png
open Compression Compression.Decoders
open Raster (bigEndian)
open Raster.Icc (code)

/-! ## Profiles -/

/-- Whether a chunk `iCCP` is long enough to be looked at: 11 bytes at least stand behind the first 81. -/
def hasProfile (data : ByteArray) : Bool := 92 ≤ data.size

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L1339-L1558
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/png.c#L1594-L1840
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrutil.c#L1361-L1634
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L1981-L2240
/-- `png_handle_iCCP` with `png_icc_check_length`, `png_icc_check_header` and `png_icc_check_tag_table`: a profile of `most` bytes at most, for an image with colors or for a gray one. -/
def profile? (h : Header) (most : Nat) (data : ByteArray) : Option ByteArray := do
  let stream := data.extract (← profileAt? 79 data) data.size
  -- What comes out before something is wrong counts.
  let head := (Zlib.decode stream { output := some 132 } .zlib).output
  guard (head.size = 132)
  let at_ (i : Nat) : Nat := bigEndian head i 4
  let (length, count) := (at_ 0, at_ 128)
  guard (132 ≤ length && length ≤ most && ((head[8]?.getD 0) ≤ 3 || length % 4 = 0) && 132 + 12 * count ≤ length && at_ 64 < 0xffff && at_ 36 = code "acsp")
  let isGray := h.type = .greyscale || h.type = .greyscaleWithAlpha
  guard (at_ 16 = code (if isGray then "GRAY" else "RGB ") && at_ 12 ≠ code "abst" && at_ 12 ≠ code "link" && (at_ 20 = code "XYZ " || at_ 20 = code "Lab "))
  let own := (Zlib.decode stream { output := some length } .zlib).output
  guard (own.size = length && (List.range count).all fun k => bigEndian own (136 + 12 * k) 4 + bigEndian own (140 + 12 * k) 4 ≤ length)
  return own

/-! ## Chunks -/

/-- Whether a type has letters only: of `A` to `Z` and `a` to `z`. -/
def hasLetters (type : ByteArray) : Bool := type.toList.all fun b => 65 ≤ b && b ≤ 90 || 97 ≤ b && b ≤ 122

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L993-L2050
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L3295-L3405
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngpread.c#L181-L389
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrutil.c#L912-L2097
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngpread.c#L167-L418
/-- What becomes of a chunk in front of the image data; none for an error. `isNew` is for 1.6.59, which Firefox has, and not 1.6.40. -/
def chunk (s : Said) (isNew : Bool) (c : Found) : Option Said := do
  let name := nameOf c.type
  let h := s.header
  if 2 ^ 31 ≤ c.length || !hasLetters c.type || isNew && byteAt c.type 2 / 32 % 2 = 1 then none
  if !c.isWhole then none
  -- Behind a header a second one is an error, and so is the end.
  if name = "IHDR" || name = "IEND" then none
  let isPalette := h.type = .indexedColor
  let isGrey := h.type = .greyscale || h.type = .greyscaleWithAlpha
  if name = "PLTE" then
    if !c.isRight then if isPalette || !isNew then none else return s
    if s.hasPalette then if isPalette || !isNew then none else return s
    -- In 1.6.40 one that isn't used counts as one that was there.
    let passed := if isNew then s else { s with hasPalette := true }
    if isGrey then return passed
    if 768 < c.length || c.length % 3 ≠ 0 then if isPalette then none else return passed
    if isNew && !isPalette && s.clear.isSome then return s
    let colors := colorsFrom c.data (if isPalette then 2 ^ h.bitDepth else 256)
    if colors.isEmpty then none
    return { s with palette := some colors, hasPalette := true, clear := none }
  -- WebKit has a function for chunks that libpng doesn't know, and says of each that it is done with it (`readChunks`).
  if isCritical c.type then if isNew || !c.isRight then none else return s
  let data := c.data
  let isEarly := !s.hasPalette
  -- The sum behind a profile is looked at, and then nobody asks how it was.
  if name = "iCCP" then return if isNew && isEarly && s.profile?.isNone && hasProfile data then { s with profile? := profile? h (2 ^ 28) data } else s
  if !c.isRight then return s
  match name with
  | "tRNS" =>
    if s.clear.isSome then return s
    let isOwn : Bool := match h.type with
      | .greyscale => c.length = 2
      | .truecolor => c.length = 6
      | .indexedColor => s.palette.any fun p => 0 < c.length && c.length ≤ p.size
      | _ => false
    return if isOwn then { s with clear := some data } else s
  | "gAMA" => return if isEarly && s.gamma.isNone && c.length = 4 && bigEndian data 0 4 < 2 ^ 31 then { s with gamma := some (bigEndian data 0 4) } else s
  | "cHRM" => return if isEarly && s.points.isNone && c.length = 32 && !(numbersFrom data).contains (2 ^ 31) then { s with points := some (numbersFrom data) } else s
  | "sRGB" => return if isEarly && !s.isSrgb && c.length = 1 && byteAt data 0 < 4 then { s with isSrgb := true } else s
  | "cICP" => return if isEarly && s.codes.isNone && c.length = 4 then { s with codes := some data } else s
  | "sBIT" => return if isEarly && s.significant.isNone && isSignificant h data then { s with significant := some data } else s
  | "eXIf" => return if s.exif.isNone && 4 ≤ c.length && [0x49492a00, 0x4d4d002a].contains (bigEndian data 0 4) then { s with exif := some data } else s
  | _ => return s

/-! ## Image data -/

/-- A stream of zlib's, with the distance of the last copy, 0 for anything else. -/
abbrev State := Zlib.State × Nat

/-- How far back a copy can go when a call begins that has `given` bytes of output before it. -/
def reach (before : Nat) (s : Zlib.State) : Nat := min before (Decoders.zlib.format.window s)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L426-L545
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrutil.c#L341-L467
/-- zlib's format for a call with so much output before it, whose window (`whave`) is as large as the stream says, or with room for every copy. -/
def format (hasWindow : Bool) (before : Nat) : Inflates State Zlib.Error where
  format := {
    start := (Decoders.zlib.format.start, 0)
    next := fun (s, _) out data pos => match Decoders.zlib.format.next s out data pos with
      | .ok (.more (.copy length distance) s') pos' =>
        if hasWindow && reach before s + (out.size - before) < distance then .error (.deflate .distanceTooFar) else .ok (.more (.copy length distance) (s', distance)) pos'
      | .ok (.more p s') pos' => .ok (.more p (s', 0)) pos'
      | .ok (.last p) pos' => .ok (.last p) pos'
      | .needsInput => .needsInput
      | .error e => .error e
    settle := fun (s, distance) => (Decoders.zlib.format.settle s, distance)
    budget := fun left (s, _) => Decoders.zlib.format.budget left s }
  body? := fun (s, _) => Decoders.zlib.body? s
  isTooFar := Decoders.zlib.isTooFar
  message := Decoders.zlib.message

/-- What there is of the rows of an image: the bytes, of how many of them the rows are given out, and whether zlib is through (`PNG_FLAG_ZSTREAM_ENDED`): its stream has ended or is wrong, or has more than the rows. -/
structure Rowed where
  data : ByteArray
  given : Nat
  isEnded : Bool

/-- Behind the last row: whether the rest of the input comes to an end, or to more output. -/
def endsIn : Decoders.Stream State → (chunks : List ByteArray) → Bool
  | z, chunks =>
    let ends (z : Decoders.Stream State) : Bool × Decoders.Stream State :=
      if z.left = 0 then (false, z) else
        let { stream := z, written, says } := (format false z.given).inflate z false 1
        (!written.isEmpty || (match says with | .error _ | .streamEnd => true | _ => false), z)
    (chunks.foldl (init := ends z) fun (isEnded, z) chunk => if isEnded then (true, z) else ends (z.feed chunk)).1

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngpread.c#L505-L764
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngpread.c#L534-L736
/-- The rows that come out of some chunks, and how many bytes they have: `rows` are those of each pass, and how many bytes each has with that of its filter. `left` is how much of the next one isn't there. -/
def rowsFrom (hasWindow : Bool) : (fuel : Nat) → Decoders.Stream State → (chunks : List ByteArray) → (rows : List (Nat × Nat)) → (left done : Nat) → Rowed
  | 0, z, _, _, _, done => ⟨z.out, done, false⟩
  | fuel + 1, z, chunks, rows, left, done =>
    match rows with
    | [] => ⟨z.out, done, endsIn z chunks⟩
    | (0, _) :: rows => rowsFrom hasWindow fuel z chunks rows ((rows.head?.map (·.2)).getD 0) done
    | (n + 1, size) :: rows =>
      if z.left = 0 then match chunks with
        | [] => ⟨z.out, done, false⟩
        | chunk :: chunks => rowsFrom hasWindow fuel (z.feed chunk) chunks ((n + 1, size) :: rows) left done
      -- What is left of a copy that the last call has begun is as far back as it was.
      else if hasWindow && z.given < z.out.size && reach z.given z.state.1 < z.state.2 then ⟨z.out, done, true⟩
      else
        let { stream := z, written, says } := (format hasWindow z.given).inflate z false left
        let isFull := written.size = left
        match says with
        | .error _ => ⟨z.out, done, true⟩
        | .streamEnd => ⟨z.out, if isFull then done + size else done, true⟩
        | .ok | .bufError => if isFull then rowsFrom hasWindow fuel z chunks ((n, size) :: rows) size (done + size) else rowsFrom hasWindow fuel z chunks ((n + 1, size) :: rows) (left - written.size) done

/-- The filtered rows of an image. -/
def rows (hasWindow : Bool) (chunks : List ByteArray) (rows : List (Nat × Nat)) : Rowed :=
  let fuel := rows.foldl (fun n one => n + one.1 + 1) (2 * chunks.length + 1)
  rowsFrom hasWindow fuel { state := (Decoders.zlib.format.start, 0) } chunks rows ((rows.head?.map (·.2)).getD 0) 0

end Images.Png.Browser.Libpng
