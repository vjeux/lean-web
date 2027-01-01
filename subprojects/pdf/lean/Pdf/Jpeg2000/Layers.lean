import Pdf.Jpeg2000.Image

/-!
# Files of JPX (ITU-T T.801, annex M)

Such a file can have several codestreams and layers, each with a header of its own, and what the header of the file says holds for all of them. Its baseline, which is what a PDF can
have, shows the first layer by the first codestream (M.9.2.2). The boxes that T.800 has are read here by the functions that read a file of JP2.
-/

namespace Pdf.Jpeg2000

open Gen (Box MoreBox)

/-- The brand of JPX (M.8), and that of its baseline (M.9.2). -/
def brandOfJpx : Nat := 0x6A707820
def brandOfBaseline : Nat := 0x6A707862

/-- Four bytes as a number. -/
def wordAt (data : ByteArray) (i : Nat) : Nat := (List.range 4).foldl (init := 0) fun all k => 256 * all + (data[i + k]?.getD 0).toNat

/-- Whether a file says by its second box that it is one of JPX, be it by itself or beside something else (M.8, M.9.2). -/
def isJpx (data : ByteArray) : Bool :=
  let count := (min (wordAt data 12) data.size - 16) / 4
  let brands := wordAt data 20 :: (List.range count).map fun i => wordAt data (28 + 4 * i)
  (Gen.boxes.lookup .ftyp).any (· = wordAt data 16) && brands.any fun own => own = brandOfJpx || own = brandOfBaseline

/-! ## Boxes (M.8, M.11) -/

/-- The boxes that T.801 adds and that say what an image is (table M.13). -/
def moreBoxOf? (code : Nat) : Option MoreBox := (Gen.moreBoxes.find? (·.2 = code)).map (·.1)

/-- Each box of a row, given to `read` by the number of its type and with nothing but its own bytes to read. They stand as in a file of JP2 (M.8). -/
def rowOf {σ : Type} (read : Nat → σ → Reader σ) : (fuel : Nat) → σ → Reader σ
  | 0, own => return own
  | fuel + 1, own => do
    if (← left) < 8 then
      note "I.2.2" (0 < (← left))
      return own
    let s ← get
    let (length, _) ← readBoxHeader
    let there ← left
    note "I.4" (there < length)
    rowOf read fuel (← within (min length there) (read (wordAt s.data (s.pos + 4)) own))

/-- The numbers of a color in CIELAB, which alone of all spaces has more behind its own number, or nothing (M.11.7.3.1, M.11.7.4.1). -/
def readLabCode : Reader (Option LabCode) := do
  if (← left) = 0 then return none
  let pair : Reader (Nat × Nat) := return (← number 4, ← number 4)
  let (l, a) := (← pair, ← pair)
  let (b, illuminant) := (← pair, ← number 4)
  note (ofT801 "M.11.7.4.1") (0 < (← left))
  return some { l, a, b, illuminant }

/-- A color specification (M.11.7.2). -/
def readColorOfJpx : Reader ColorSpecification := do
  let s ← get
  let own ← readColor
  if own.method ≠ .enumerated 14 then return own
  set { s with pos := s.pos + 7 }
  return { own with method := .lab (← readLabCode) }

/-- The header of one of the three that a file can have, before its boxes are read. T.800's own functions take the first box of a header for that of the image, which here can stand
behind others or in the header of the codestream (M.11.5.1); so one box counts as read. -/
def noHeader : FileHeader := { seen := [some .jp2h] }

/-- A box of a header that T.800 has, too (M.11.5). -/
def readSharedBox (kind : Box) (header : FileHeader) : Reader FileHeader := do
  match kind with
  | .ihdr =>
    let isFirst := !header.seen.contains (some .ihdr)
    note (ofT801 "M.11.5.1") !isFirst
    if isFirst then readImageHeader { header with seen := some .ihdr :: header.seen } else return header
  | .colr =>
    note "I.5.3" (header.colors ≠ [] && header.seen.head? ≠ some (some .colr))
    return { header with colors := header.colors ++ [← readColorOfJpx], seen := some .colr :: header.seen }
  | _ => readHeaderBox (some kind) header

/-- One that says nothing of the image here, and can be about rights (T.800, I.6). -/
def passBox (kind : Option Box) (header : FileHeader) : FileHeader := { header with rights := header.rights.and kind }

/-- A box in the header of the file (M.11.5). -/
def readDefaultBox (code : Nat) (header : FileHeader) : Reader FileHeader :=
  match boxOf? code with
  | some kind => readSharedBox kind header
  | none => readHeaderBox none header


/-! ## Pieces of a file (M.4, M.11.3, M.11.4) -/

/-- The pieces that a list names (M.11.3.1), each from a byte of the file on up to another one. In the baseline all are in this file, one behind the other (M.9.2.5, M.9.2.6). In
another order they are still these pieces, and that is said. -/
def readPieces : Reader (List (Nat × Nat)) := do
  let s ← get
  let (length, _) ← readBoxHeader
  if moreBoxOf? (wordAt s.data (s.pos + 4)) ≠ some .flst then refuse (ofT801 "M.11.3")
  within length do
    let count ← number 2
    let all ← (List.range count).mapM fun _ => do
      let (first, length) := (← number 8, ← number 4)
      if (← number 2) ≠ 0 then refuse (ofT801 "M.9.2.5")
      if s.data.size < first + length then throw (.wrong ⟨(← get).pos, .dataEnd⟩)
      return (first, first + length)
    note (ofT801 "M.11.3.1") (0 < (← left))
    note (ofT801 "M.9.2.5") ((all.zip all.tail).any fun (own, next) => next.1 < own.2)
    return all

/-- What stands in some pieces of a file, one behind the other. -/
def inPieces (data : ByteArray) (pieces : List (Nat × Nat)) : ByteArray :=
  pieces.foldl (init := .empty) fun all (first, last) => all ++ data.extract first last

/-- A box that stands in the header of a codestream or of a layer, or one of which only the place is said there, which counts as if it stood there (M.11.4; M.11.6/39, M.11.7/40).
None of them leads to another one that only says a place. -/
def orReferenced {σ : Type} (read : Nat → σ → Reader σ) (code : Nat) (own : σ) : Reader σ := do
  if moreBoxOf? code ≠ some .cref then return ← read code own
  let code ← number 4
  if moreBoxOf? code = some .cref then refuse (ofT801 "M.11.4")
  let pieces ← readPieces
  elsewhere (inPieces (← get).data pieces) (read code own)

/-! ## The header of a codestream and that of a layer (M.11.6, M.11.7) -/

/-- A box in the header of a codestream (M.11.6). -/
def readStreamBox (code : Nat) (header : FileHeader) : Reader FileHeader :=
  match boxOf? code with
  | some kind => if [Box.ihdr, .bpcc, .pclr, .cmap].contains kind then readSharedBox kind header else return passBox (some kind) header
  | none => return passBox none header

/-- How much of a layer is there, by the shortest way to say it (M.11.7.6): by the last channel, which the colors can have in them already, or by one color that stands for nothing.
Which one that is is read by nobody here, for images in a PDF don't have it (ISO 32000-2, 7.4.9). -/
inductive Opacity where
  | last (isMixed : Bool)
  | key
deriving Repr, DecidableEq, Inhabited

def readOpacity : Reader Opacity := do
  match ← number 1 with
  | 0 => return .last false
  | 1 => return .last true
  | 2 => return .key
  | _ => refuse (ofT801 "M.11.7.6")

/-- What the header of a layer says (M.11.7): of colors and channels what the header of a file can say, and how much of it is there. -/
structure LayerHeader where
  header : FileHeader := noHeader
  opacity : Option Opacity := none
  /-- The boxes of T.801 that were there. -/
  seen : List MoreBox := []
deriving Inhabited

/-- A box in the header of a layer (M.11.7). Its color specifications stand in a box of their own (M.11.7.1), and it has either definitions of channels or the shortest way to say which
one is for how much is there (M.11.7.6). One that says that the samples of a channel are no whole numbers is for readers of more than the baseline, and is passed over (M.12; see
T.801, M.11.7.8). -/
def readLayerBox (code : Nat) (layer : LayerHeader) : Reader LayerHeader := do
  if let some kind := boxOf? code then
    return { layer with header := ← if [Box.cdef, .res].contains kind then readSharedBox kind layer.header else pure (passBox (some kind) layer.header) }
  let layer := { layer with header := passBox none layer.header }
  let some kind := moreBoxOf? code | return layer
  if layer.seen.contains kind then
    note (ofT801 "M.11.7")
    return layer
  let layer := { layer with seen := kind :: layer.seen }
  match kind with
  | .cgrp =>
    let read (code : Nat) (header : FileHeader) : Reader FileHeader := if boxOf? code = some .colr then readSharedBox .colr header else return header
    return { layer with header := ← rowOf (orReferenced read) ((← left) + 1) layer.header }
  | .opct => return { layer with opacity := some (← readOpacity) }
  | .creg =>
    -- Of each codestream its number, and how its grid lies on that of the layer. In the baseline a layer is made of one, the first one (M.9.2.2).
    let _ ← number 4
    let all ← many (do let own ← number 2; let _ ← number 4; return own) (← left)
    note (ofT801 "M.9.2.2") (all ≠ [0])
    return layer
  | _ => return layer

/-! ## The file (M.5, M.8, M.9.2) -/

structure JpxFile where
  /-- What a file of JP2 can say, too. -/
  file : JpFile := {}
  /-- The header of the first codestream, and that of the first layer (M.9.2.2). -/
  ofStream : Option FileHeader := none
  ofLayer : Option LayerHeader := none
  /-- Where the first codestream is: from one byte up to another one, or in several pieces (M.11.3). -/
  codestream : Option (List (Nat × Nat)) := none
  /-- Whether there were data that only the pieces of something else are about (M.11.9). -/
  hasData : Bool := false
deriving Inhabited

/-- A box of the file itself. Of the codestreams and of both kinds of headers the first one counts, and so nothing is read of the others (M.9.2.2, M.9.2.3). A codestream in pieces is one
as the others are (M.11.3). -/
def readJpxBox (code : Nat) (own : JpxFile) : Reader JpxFile := do
  let s ← get
  let kind := boxOf? code
  if kind = some .jp2h then
    -- In the baseline it stands in front of everything that it is about (M.9.2.7).
    note (ofT801 "M.9.2.7") (own.hasData || own.codestream.isSome || own.ofStream.isSome || own.ofLayer.isSome)
    note "I.5.3" own.file.header.isSome
    if own.file.header.isSome then return own
    let header ← rowOf readDefaultBox ((← left) + 1) noHeader
    return { own with file := { own.file with header := some header, count := own.file.count + 1, rights := own.file.rights.or header.rights } }
  if kind = some .jp2c then return if own.codestream.isSome then own else { own with codestream := some [(s.pos, s.stop)] }
  let own := { own with file := ← readFileBox kind own.file }
  match moreBoxOf? code with
  | some .ftbl => if own.codestream.isSome then return own else return { own with codestream := some (← readPieces) }
  | some .jpch => if own.ofStream.isSome then return own else return { own with ofStream := some (← rowOf (orReferenced readStreamBox) ((← left) + 1) noHeader) }
  | some .jplh => if own.ofLayer.isSome then return own else return { own with ofLayer := some (← rowOf (orReferenced readLayerBox) ((← left) + 1) {}) }
  | some .mdat => return { own with hasData := true }
  | _ => return own

/-- The header of the image that a file shows: that of the file, and what those of the first codestream and of the first layer say in its place, or beside it (M.5.2.1). In the baseline
they say nothing that the file's header says, too (M.9.2.7). -/
def JpxFile.whole (own : JpxFile) : FileHeader :=
  let header := own.file.header.getD noHeader
  let stream := own.ofStream.getD noHeader
  let layer := own.ofLayer.getD {}
  let ofImage := if stream.seen.contains (some .ihdr) then stream else header
  { ofImage with
    depths := stream.depths <|> if stream.seen.contains (some .ihdr) then none else header.depths
    palette := stream.palette <|> header.palette, mappings := stream.mappings <|> header.mappings
    colors := if layer.header.colors.isEmpty then header.colors else layer.header.colors
    -- Definitions that hold for all layers say nothing where a layer has the shorter way (M.11.7/22).
    channels := if layer.opacity.isSome then none else layer.header.channels <|> header.channels
    capture := layer.header.capture <|> header.capture, display := layer.header.display <|> header.display
    rights := (header.rights.or stream.rights).or layer.header.rights }

/-- Whether a reader of JP2 can read the file, too (T.800, I.5.2; M.8). What T.800 says of colors and channels holds for it then. -/
def JpxFile.isBoth (own : JpxFile) : Bool := own.file.compatible.contains ownBrand

/-- A file of JPX. One that is nothing else says so by its brand and by the next number of its version (M.8), and what a PDF has of it is its baseline, which says so, too (M.9.2). Its
color specifications say how close they are to the right space (table M.23). -/
def readJpx : Reader JpxFile := do
  let own ← rowOf readJpxBox ((← left) + 1) {}
  let { brand, minor, compatible, rights, header, .. } := own.file
  note (ofT801 "M.8") (!own.isBoth && (brand ≠ brandOfJpx || minor ≠ 1 || !compatible.contains brandOfJpx))
  note (ofT801 "M.9.2") (!own.isBoth && !compatible.contains brandOfBaseline)
  note (ofT801 "M.9.2.7") header.isNone
  if own.codestream.isNone then refuse "I.5.4"
  let header := own.whole
  if !header.seen.contains (some .ihdr) then refuse (ofT801 "M.11.5.1")
  checkHeader header
  note "I.5.3.1" (!(rights.or header.rights).agree header.hasRights)
  note "I.5.3.3" (own.isBoth && header.colors.head?.any fun own => !own.isOwn)
  note (ofT801 "M.11.7.2") (brand = brandOfJpx && header.colors.any fun own => own.approximation = 0 || 4 < own.approximation)
  return own

/-! ## The image (M.9.2.2, M.9.2.8) -/

/-- The channels of a layer of which the last one is for how much of the others is there (M.11.7.6). -/
def withOpacity (opacity : Option Opacity) (channels : Array ChannelPlane) : Except Stop (Array ChannelPlane) :=
  match opacity with
  | some (.last isMixed) =>
    if channels.size < 2 then .error (.wrong ⟨0, .jpeg2000 (ofT801 "M.11.7.6")⟩)
    else .ok (channels.modify (channels.size - 1) fun own => { own with kind := if isMixed then 2 else 1, association := 0 })
  | _ => .ok channels

/-- The image that a file of JPX shows: its first layer by its first codestream. Each color can have several channels there (M.11.7.5), but for a file that is one of JP2, too. -/
def readLayer (data : ByteArray) (most : Nat) : Except Stop Image := do
  let (own, s) ← readJpx { data, stop := data.size }
  let header := own.whole
  let pieces := own.codestream.getD []
  let first := (pieces.head?.map (·.1)).getD 0
  let picture ← match pieces with
    | [(first, last)] => decode data most first (some last)
    | pieces => decode (inPieces data pieces) most
  let channels ← withOpacity (own.ofLayer.bind (·.opacity)) (← defined header (← mapped header picture.planes))
  let faults := (if agrees header picture.size then [] else [⟨first, .jpeg2000 "I.5.3.1"⟩]) ++
    if !own.isBoth || channelsAgree channels header.colors then [] else [⟨first, .jpeg2000 "I.5.3.6"⟩]
  return { size := picture.size, channels, colors := header.colors, isExtended := own.file.brand ≠ ownBrand, header := some header
           faults := s.faults.reverse ++ faults ++ picture.faults }

/-- An image in JPEG 2000, be it a codestream, a file of JP2 or one of JPX. -/
def readAnyImage (data : ByteArray) (most : Nat) : Except Stop Image :=
  if isFile data && isJpx data then readLayer data most else readImage data most

end Pdf.Jpeg2000
