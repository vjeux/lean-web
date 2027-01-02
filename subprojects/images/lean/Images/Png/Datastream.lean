import Images.Gen.Png.Order
import Images.Png.Check
import Images.Png.Chunks
import Images.Png.Crc
import Images.Png.Order

/-!
# Reading a datastream chunk by chunk (PNG 3 §4.8, §5, §13.1, §13.2, §13.5)

`Images.Png.chunks` takes a file that is a signature and chunks, and nothing else. A decoder gets files that are cut short or damaged, and shows what it
can: "PNG decoders should detect errors as early as possible, recover from errors whenever possible, and fail gracefully otherwise." (§4.10) So this one
goes through the chunks as they come, keeps those that have their place and that say something the text allows, and names everything that is wrong:
"Provide helpful messages describing errors, including recoverable errors." (§13.1)
-/

namespace Images.Png

open Images.Gen.Png
open scoped Raster

/-- What can be wrong with a datastream. A chunk is named by its number, and the first one is 0. -/
inductive Problem where
  /-- "Decoders should verify that all eight bytes of the PNG signature are correct." (§13.1) -/
  | signature
  /-- "unexpected termination, in which the datastream is truncated" (§13.1): the bytes end inside of a chunk, or before `IEND`. -/
  | endOfStream
  /-- The chunk is none that the text has, whatever its data are. -/
  | chunk (chunk : Nat) (wrong : WrongChunk)
  /-- "Encountering an unknown critical chunk is a fatal condition for any decoder trying to extract the image from the datastream. A decoder that ignored a
  critical chunk could not know whether the image it extracted was the one intended by the encoder." (§13.1) -/
  | unknownCritical (chunk : Nat)
  /-- The chunk stands where table 7 does not have it, or there is one of its type already (§5.6). "There shall not be more than one PLTE chunk." (§11.2.2) "There may be
  multiple IDAT chunks; if so, they shall appear consecutively with no other intervening chunks." (§11.2.3) -/
  | misplaced (chunk : Nat) (type : ChunkType)
  /-- "For known-length chunks, such as IHDR, decoders should treat an unexpected chunk length as an error." (§13.2) "A chunk length not divisible by 3 is an
  error." (§11.2.2) The data are not those that the table of the type has. "A tRNS chunk shall not appear for color types 4 and 6, since a full alpha channel is already
  present in those cases." (§11.3.1.1) -/
  | data (chunk : Nat) (type : ChunkType)
  /-- "Unexpected values in fields of known chunks (for example, an unexpected compression method in the IHDR chunk) shall be checked for and treated as errors."
  (§13.2) -/
  | value (chunk : Nat) (type : ChunkType) (wrong : Wrong)
  /-- "The IHDR chunk shall be the first chunk in the PNG datastream." (§11.2.1) "For color type 3 (indexed-color), the PLTE chunk is required." (§11.2.2) And there has to be a
  chunk with image data (§5.6). -/
  | missing (type : ChunkType)
  /-- "Multiple sPLT chunks are permitted, but each shall have a different palette name." (§11.3.4.4) -/
  | samePaletteName (chunk : Nat)
  /-- "It is recommended that the sRGB and iCCP chunks do not appear simultaneously in a PNG datastream." (§11.3.2.5) "Unless a cICP chunk exists, a PNG
  datastream should contain at most one embedded profile, whether specified explicitly with an iCCP or implicitly with an sRGB chunk." (§11.3.2.3) -/
  | twoProfiles
  /-- "It is recommended that a PNG encoder that writes the sRGB chunk also write a gAMA chunk (and optionally a cHRM chunk) for compatibility with decoders that do not use the sRGB chunk.
  Only the following values shall be used." (§11.3.2.5) And there are others. -/
  | otherThanSRGB
  /-- "Since mDCV was originally created as supplemental static metadata meant to optimize the tone-mapping of images on a video display target, a cICP chunk must accompany the
  use of mDCV in order to establish the basic characteristics of the image content." (§11.3.2.7) -/
  | masteringWithoutCodePoints
  /-- "Similarly there could be data after the IEND chunk which could contain anything, including malicious code." (§13.3) -/
  | afterEnd
deriving Repr, DecidableEq

/-- The two classes of errors: "Errors in a PNG datastream fall into two general classes:" (§4.10) -/
inductive ErrorClass where
  /-- "transmission errors or damage to a computer file system, which tend to corrupt much or all of the datastream;" (§4.10) "Examples of transmission errors are transmission in
  "text" or "ascii" mode, in which byte codes 13 and/or 10 may be added, removed, or converted throughout the datastream; unexpected termination, in which the datastream is
  truncated; or a physical error on a storage device, in which one or more blocks (typically 512 bytes each) will have garbled or random values." (§13.1) -/
  | transmission
  /-- "syntax errors, which appear as invalid values in chunks, or as missing or misplaced chunks. Syntax errors can be caused not only by encoding mistakes, but also by the use of
  registered or private values, if those values are unknown to the decoder." (§4.10) -/
  | syntax
deriving Repr, DecidableEq

/-- The class of a problem, and `none` for what is no error. "A PNG signature mismatch, a CRC mismatch, or an unexpected end-of-stream indicates a corrupted datastream, and may be
regarded as a fatal error." (§13.1) "Some examples of syntax errors are an invalid value for a row filter, an invalid compression method, an invalid chunk length, the absence of a
PLTE chunk before the first IDAT chunk in an indexed image, or the presence of multiple gAMA chunks." (§13.1) A type that has other bytes than letters is more probably damaged
than defined. -/
def Problem.errorClass? : Problem → Option ErrorClass
  | .signature | .endOfStream | .chunk _ .crc | .chunk _ .chunkType => some .transmission
  | .chunk _ .length | .misplaced .. | .data .. | .missing _ | .samePaletteName _ | .otherThanSRGB | .masteringWithoutCodePoints | .unknownCritical _ => some .syntax
  | .value _ _ wrong => if wrong.level = .must then some .syntax else none
  | .chunk _ .reservedBit | .twoProfiles | .afterEnd => none

/-- What a decoder has of a datastream. -/
structure Reading where
  /-- The header and the size of the palette, once they are there. -/
  known : Option Known := none
  /-- The chunks that count, in their order. All image data are one chunk here: "The compressed datastream is then the concatenation of the contents of the data
  fields of all the IDAT chunks (noting that data fields may be of zero length)." (§11.2.3) They stand here once something follows them. "It is important to emphasize
  that the boundaries between IDAT chunks are arbitrary and can fall anywhere in the zlib datastream. There is not necessarily any correlation between IDAT chunk
  boundaries and deflate block boundaries or any other feature of the zlib data. For example, it is entirely possible for the terminating zlib check value to be split
  across IDAT chunks." (§10.2) "Similarly, there is no required correlation between the structure of the image data (i.e., scanline boundaries) and deflate block boundaries
  or IDAT chunk boundaries." (§10.2) "The complete filtered PNG image is represented by a single zlib datastream that is stored in a number of IDAT chunks." (§10.2) "It is
  important to emphasize that IDAT chunk boundaries have no semantic significance and can occur at any point in the compressed datastream. There is no required correlation
  between the structure of the image data (for example, scanline boundaries) and deflate block boundaries or IDAT chunk boundaries. The complete image data is represented by a
  single zlib datastream that is stored in some number of IDAT chunks; a decoder that assumes any more than this is incorrect." (§13.8) "When processing an image compressed by
  compression method 0, the decoder assumes no more than that the complete image data is represented by a single compressed datastream that is stored in some number of IDAT
  chunks." (§15.3.3) -/
  chunks : Array ChunkData := #[]
  /-- The image data that came last. -/
  imageData : Option ByteArray := none
  /-- The types of the chunks so far, `none` for an unknown one, as far as rules can ask for them (`remember`). -/
  types : List (Option ChunkType) := []
  problems : Array Problem := #[]
deriving Repr

/-- With one more problem. -/
def Reading.note (r : Reading) (p : Problem) : Reading := { r with problems := r.problems.push p }

/-- Whether a chunk of a type may stand behind chunks of these types, by the lines of table 7 that are about it (§5.6): its own, and those that name it. Image data always have to come, so the data of
a frame, which stand behind them, have no place before they do. -/
def hasPlace (types : List (Option ChunkType)) (type : ChunkType) : Bool :=
  (type != .fdAT || types.contains (some .IDAT)) && (criticalChunks ++ ancillaryChunks).all fun rule =>
    !(rule.chunkType = type || rule.constraints.any (·.others.contains type)) || rule.holdsSoFar (types ++ [some type])

/-- The types with one more that has its place there. One that is there already says nothing new, but for the first chunk behind image data, which ends them. So the list stays short,
whatever a file has. -/
def remember (types : List (Option ChunkType)) (type : Option ChunkType) : List (Option ChunkType) :=
  if types.contains type && types.getLast? != some (some .IDAT) then types else types ++ [type]

/-- The image data are over when another chunk comes. -/
def Reading.closed (r : Reading) : Reading := match r.imageData with
  | none => r
  | some data => { r with chunks := r.chunks.push (.IDAT ⟨data⟩), imageData := none }

/-- The colors of the image: the header without a palette, or the palette. -/
def Reading.learn (r : Reading) : ChunkData → Reading
  | .IHDR header => { r with known := some { header } }
  | .PLTE palette => { r with known := r.known.map fun known => { known with colors := palette.entries.size } }
  | _ => r

/-- With one more chunk that counts. -/
def Reading.keep (r : Reading) (type : ChunkType) (data : ChunkData) : Reading :=
  match data with
  | .IDAT ⟨more⟩ => match r.imageData with
    | some data => { r with imageData := some (data ++ more) }
    | none => { r with imageData := some more, types := remember r.types (some type) }
  | data => let r := (r.closed.learn data); { r with chunks := r.chunks.push data, types := remember r.types (some type) }

/-- Whether something wrong in the data of a type ends the reading: "However, it is recommended that unexpected field values be treated as fatal errors only in critical
chunks. An unexpected value in an ancillary chunk can be handled by ignoring the whole chunk as though it were an unknown chunk type. (This recommendation assumes that the
chunk's CRC has been verified." (§13.2) "The PNG decoder has to determine whether a syntax error is fatal (unrecoverable) or not, depending on its requirements and the situation. For
example, most decoders can ignore an invalid IEND chunk; a text-extraction program can ignore the absence of IDAT; an image viewer cannot recover from an empty PLTE chunk in an
indexed image but it can ignore an invalid PLTE chunk in a truecolor image; and a program that extracts the alpha channel can ignore an invalid gAMA chunk, but may consider the
presence of two tRNS chunks to be a fatal error." (§13.1) This is what is needed for the image. -/
def Reading.isFatal (r : Reading) (type : ChunkType) : Bool :=
  !ancillaryBit type.bytes && !(type = .PLTE && r.known.any fun known => known.type? != some .indexedColor)

/-- With a chunk that is not used. It stands between image data all the same, which "shall appear consecutively with no other intervening chunks." (§11.2.3) -/
def Reading.pass (r : Reading) : Reading := { r.closed with types := remember r.types none }

/-- A problem of a chunk that is not used: the reading goes on, or ends with it (`.error`). -/
def Reading.refuse (r : Reading) (isFatal : Bool) (p : Problem) : Except Reading Reading :=
  if isFatal then .error (r.note p) else .ok (r.pass.note p)

/-- Whether a chunk is a palette without a color, in an image that has colors of its own. The text lets a viewer ignore it (§13.1), and no browser does. Neither does this. -/
def isEmptyPalette (known : Known) : ChunkData → Bool
  | .PLTE palette => palette.entries.isEmpty && (known.type? = some .truecolor || known.type? = some .truecolorWithAlpha)
  | _ => false

/-- Whether an image has the colors that its image data need: "For color type 3 (indexed-color), the PLTE chunk is required." (§11.2.2) -/
def Known.hasColors (known : Known) : Bool := known.type? != some .indexedColor || known.colors != 0

/-- Whether image data can come now. -/
def Reading.takesData (r : Reading) : Bool := hasPlace r.types .IDAT && r.known.any (·.hasColors)

/-- The header that some data are, and one that says nothing for others. -/
def headerIn : ChunkData → IHDR
  | .IHDR header => header
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- What a decoder does with one more chunk. "Decoders shall recognize chunk types by a simple four-byte literal comparison; it is incorrect to perform case conversion on chunk
types." (§13.5) "The property bits are an inherent part of the chunk type, and hence are fixed for any chunk type. Thus, CHNK and cHNk would be unrelated chunk types, not the same
chunk with different properties." (§5.4) "Decoders should test the properties of an unknown chunk type by numerically testing the specified bits." (§13.5) "The highest bit (value 128)
of a byte is numbered bit 7; the lowest bit (value 1) is numbered bit 0." (§7.1)

"Three classes of PNG chunks are relevant to this philosophy. For the purposes of this classification, an "unknown chunk" is either one whose type was
genuinely unknown to the decoder's author, or one that the author chose to treat as unknown, because default handling of that chunk type would be sufficient
for the program's purposes. Other chunks are called "known chunks". Given this definition, the three classes are as follows:" (§13.1) "known chunks, which necessarily includes all of the critical chunks
defined in this specification (IHDR, PLTE, IDAT, IEND)" (§13.1), "unknown critical chunks (bit 5 of the first byte of the chunk type is 0)" (§13.1) and "unknown ancillary chunks (bit 5
of the first byte of the chunk type is 1)" (§13.1). "Encountering an unknown ancillary chunk is never an error. The chunk can simply be ignored." (§13.1) "An unknown
chunk type is not to be treated as an error unless it is a critical chunk." (§13.2) "An unknown chunk type is not treated as an error unless it is a critical chunk." (§15.3.3) "A decoder
encountering an unknown chunk in which the ancillary bit is 1 may safely ignore the chunk and proceed to display the image. A decoder trying to extract the image, upon encountering an
unknown chunk in which the ancillary bit is 0, indicating a critical chunk, shall indicate to the user that the image contains information it cannot safely interpret." (§13.5)
"Encountering an unknown chunk in which the ancillary bit is 0 generates an error if the decoder is attempting to extract the image." (§15.3.3) "A chunk type in which the reserved bit
is set is treated as an unknown chunk type." (§15.3.3)

`known chunks` are those of the text here, and each of them is looked at: "The first four are termed critical chunks, which shall be understood and correctly interpreted according to
the provisions of this specification." (§4.8.2) "However, decoders are encouraged to interpret these chunks when appropriate and feasible." (§13.5) "Unexpected values in fields of
known chunks (for example, an unexpected compression method in the IHDR chunk) are treated as errors." (§15.3.3) "An error is reported if an unrecognized value is encountered in the bit
depth, color type, compression method, filter method, or interlace method bytes of the IHDR chunk." (§15.3.3) "No assumptions are made concerning the positioning of any ancillary chunk
other than those that are specified by the chunk ordering rules." (§15.3.3) "Decoders shall not assume more about the positioning of any ancillary chunk than is specified by the chunk
ordering rules." (§14.3.2)

`number` is that of the chunk, which is not too long. One with another check value is not used, and ends the reading when the image needs it: "A PNG signature mismatch, a CRC mismatch, or an
unexpected end-of-stream indicates a corrupted datastream, and may be regarded as a fatal error." (§13.1) Image data are there before their check value is, and stay. "A decoder could try to salvage
something from the datastream, but the extent of the damage will not be known." (§13.1) So the data of a frame (`fdAT`) stay, too, and the reading goes on, as all browsers do it. -/
def Reading.add (r : Reading) (number : Nat) (chunk : Chunk) : Except Reading Reading :=
  let isAncillary := ancillaryBit chunk.chunkType
  let own := wrongsOfChunk chunk
  if own.contains .crc && chunk.chunkType != ChunkType.fdAT.bytes then
    let r := if chunk.chunkType = ChunkType.IDAT.bytes && r.takesData then r.keep .IDAT (.IDAT ⟨chunk.chunkData⟩) else r
    r.refuse ((ChunkType.of? chunk.chunkType).elim (!isAncillary) r.isFatal) (.chunk number .crc)
  else
  let r := own.foldl (fun r wrong => r.note (.chunk number wrong)) r
  match ChunkType.of? chunk.chunkType with
  | none => if isAncillary then .ok r.pass else .error (r.note (.unknownCritical number))
  | some type =>
    let isPlaced := hasPlace r.types type
    -- A second control in front of the image data is used, and is no less a problem (`Search.add`).
    let isSecond := type = .fcTL && !isPlaced
    let r := if isSecond then r.note (.misplaced number type) else r
    if number = 0 && type != .IHDR then .error (r.note (.missing .IHDR))
    else if !isPlaced && !isSecond then r.refuse (r.isFatal type) (.misplaced number type)
    else match (ChunkData.layout type (r.known.elim 0 (·.header.colorType))).of chunk.chunkData with
    | none => r.refuse (r.isFatal type) (.data number type)
    | some data =>
      let known := r.known.getD { header := headerIn data }
      let wrongs := wrongs known data
      let noted := { r with problems := r.problems ++ (wrongs.map (.value number type)).toArray }
      if wrongs.any (·.dropsChunk) then if r.isFatal type || isEmptyPalette known data then .error noted else .ok noted.pass
      else match data with
        | .IDAT _ =>
          if known.hasColors then .ok (noted.keep type data) else .error (noted.note (.missing .PLTE))
        | .sPLT palette =>
          if r.chunks.any fun | .sPLT other => other.paletteName = palette.paletteName | _ => false then .ok (noted.pass.note (.samePaletteName number))
          else .ok (noted.keep type data)
        | _ => .ok (noted.keep type data)

/-- How the reading of a datastream ended. -/
inductive Stopped where
  /-- With `IEND`: "The IEND chunk marks the end of the PNG datastream." (§11.2.4) -/
  | atEnd
  /-- The bytes end before that. -/
  | needsInput
  /-- "When a fatal condition occurs, the decoder should fail immediately, signal an error to the user if appropriate, and optionally continue displaying any image
  data already visible to the user (i.e. "fail gracefully")." (§13.1) The last problem says which. -/
  | fatal
deriving Repr, DecidableEq

/-- What there is of the data of a chunk that is not all there, when it is image data that may stand here: "Sometimes this is impractical, for example when a
streaming PNG decoder is processing a large IDAT chunk. In this case the CRC should be checked when the end of the chunk is reached." (§13.1) -/
def Reading.addPart (r : Reading) (file : ByteArray) (i : Nat) : Reading :=
  if i + 8 ≤ file.size && file.extract (i + 4) (i + 8) = ChunkType.IDAT.bytes && r.takesData then
    r.keep .IDAT (.IDAT ⟨file.extract (i + 8) (min file.size (i + 8 + Raster.bigEndian file i 4))⟩)
  else r

/-- The chunks from byte `i` on, `number` of which came before. "The chunk data length may be any number of bytes up to the maximum; therefore, implementors cannot assume that
chunks are aligned on any boundaries larger than bytes." (§5.3) A chunk that says that it has more bytes than it may have ends the reading there, before they come. "When a non-fatal error occurs, the decoder should signal a warning to the user if appropriate,
recover from the error, and continue processing normally." (§13.1) -/
def readChunks (file : ByteArray) : (fuel i number : Nat) → Reading → Reading × Stopped
  | 0, _, _, r => (r.note .endOfStream, .needsInput)
  | fuel + 1, i, number, r =>
    if i + 4 ≤ file.size && mostLength < Raster.bigEndian file i 4 then (r.note (.chunk number .length), .fatal)
    else match Chunk.layout.read file i file.size with
    | none => ((r.addPart file i).note .endOfStream, .needsInput)
    | some (chunk, j) => match r.add number chunk with
      | .error r => (r, .fatal)
      | .ok r =>
        if r.types.getLast? = some (some .IEND) then (if j < file.size then r.note .afterEnd else r, .atEnd)
        else readChunks file fuel j (number + 1) r

/-- What is wrong with the chunks as a whole, once all of them are there. -/
def Reading.atLast (r : Reading) : Reading :=
  let has (type : ChunkType) := r.types.contains (some type)
  let r := if has .IDAT then r else r.note (.missing .IDAT)
  let r := if has .iCCP && has .sRGB then r.note .twoProfiles else r
  let isOther := r.chunks.any fun | .gAMA x => x != sRGB.gAMA | .cHRM x => x != sRGB.cHRM | _ => false
  let r := if has .sRGB && isOther then r.note .otherThanSRGB else r
  if has .mDCV && !has .cICP then r.note .masteringWithoutCodePoints else r

/-- What a decoder reads of a file. "Detect errors as early as possible using the PNG signature bytes and CRCs on each chunk." (§13.1) "Recover from an error, if possible; otherwise fail
gracefully. Errors that have little or no effect on the processing of the image may be ignored, while those that affect critical data shall be dealt with in a manner appropriate to
the application." (§13.1) The problems are all there, for whoever uses this to deal with. "The PNG datastream consists of a PNG signature (see 5.2 PNG signature) followed by a sequence of chunks (see 11. Chunk
specifications). Each chunk has a chunk type which specifies its function." (§4.8.1) -/
def read (file : ByteArray) : Reading × Stopped :=
  if file.extract 0 signature.size = signature then
    let (r, stopped) := readChunks file (file.size + 1) signature.size 0 {}
    -- What is not there of a file that is cut can still come.
    (if stopped = .atEnd then r.atLast else r.closed, stopped)
  else if file.size < signature.size && signature.extract 0 file.size = file then ({ problems := #[.endOfStream] }, .needsInput)
  else ({ problems := #[.signature] }, .fatal)

end Images.Png
