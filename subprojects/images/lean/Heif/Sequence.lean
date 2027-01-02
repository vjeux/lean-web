import Codecs.Av1.Light
import Codecs.Av1.Parameter
import Heif.Read
import Mp4.Fragments

/-!
# Image sequences (ISO/IEC 23008-12, 7; ISO/IEC 23000-22, 6.6, 7.4 and 8.6; AVIF 3 and 6.3)

A sequence is a track of pictures. It is presented as any track is, by edits that say what of it is shown and for how long, and its transparency is another track, which has a picture for the time of each of its pictures.

What an image item has in properties a track has in boxes of its sample entry, and one function reads them. A clean aperture is applied before the matrix of the track (ISO/IEC 14496-12, 12.1.4.1).

`File.choose` says whether a file is shown as an item or as a track, by what somebody asks for.
-/

namespace Heif

open Raster Raster.Sdl Mp4 Images Mp4.Gen.Iso14496_12

/-! ## Sample entries -/

/-- How the samples of a visual track are coded, and what is said of its pictures (ISO/IEC 14496-12, 12.1.3). -/
structure Entry where
  type : Nat
  /-- How many samples a picture has across and down, as the codec gives it. -/
  width : Nat
  height : Nat
  /-- The boxes behind the fields, as the properties of an item. -/
  properties : List Owned
  /-- What an auxiliary track is for (7.5.3.4). -/
  auxiliary : Option ByteArray := none
  /-- What a decoder gets before the samples: the OBUs of the configuration (`av1-isobmff`, 2.3.4). -/
  header : ByteArray := .empty
deriving Inhabited

/-- None if the box has too few bytes for such an entry. Behind the 8 bytes of every `SampleEntry` and the 70 of a `VisualSampleEntry` stand boxes, in any order (ISO/IEC 14496-12, 8.5.2.1).
[ISO/IEC 14496-12: 8.5.2.1/3, 5, 17, 18, 20; 12.1.3.1/1; 12.1.3.3/8] -/
def entry? (box : Box) (data : ByteArray) : Option Entry := do
  guard (box.payload + 78 ≤ box.stop)
  -- [av1sampleentry-syntax/data-1]
  let fields ← VisualSampleEntry.read language data box.payload (box.payload + 78) { numbers := [("codingname", box.type), ("format", box.type)] }
  let behind := (box.inside data 78).all
  let auxi := (known? behind data "auxi" Gen.Iso23008_12.AuxiliaryTypeInfoBox).bind fun one => Gen.Iso23008_12.AuxiliaryTypeInfoBox.read language data one.payload one.stop
  -- [av1sampleentry-syntax/data-1]
  let av1C := (first? behind "av1C").bind fun one => Mp4.Gen.Av1Isobmff.AV1CodecConfigurationBox.read language data one.payload one.stop
  return {
    type := box.type, width := fields.get VisualSampleEntry.width, height := fields.get VisualSampleEntry.height
    properties := behind.map fun one => { isEssential := false, type := one.type, own := .of one data }
    auxiliary := auxi.map (·.get Gen.Iso23008_12.AuxiliaryTypeInfoBox.aux_track_type)
    -- [av1codecconfigurationbox-syntax/data-1]
    header := (av1C.map fun own => (own.get Mp4.Gen.Av1Isobmff.AV1CodecConfigurationBox.av1Config).fields.get Mp4.Gen.Av1Isobmff.AV1CodecConfigurationRecord.configOBUs).getD .empty }

/-! ## Decoding a track -/

/-- A track whose samples somebody can decode. -/
structure Pictures where
  track : Track
  /-- An entry for each `SampleEntry`, none where a type is not known. -/
  entries : Array (Option Entry)
  /-- How a picture lies in the end: by the matrix of the track and then by that of the movie. -/
  orientation : Orientation := {}
deriving Inhabited

/-- The entry that says how a sample is coded. [ISO/IEC 14496-12: 8.5.2.1/6] -/
def Pictures.entryOf (own : Pictures) (sample : Sample) : Option Entry := if sample.entry = 0 then none else (own.entries[sample.entry - 1]?).join

/-- A decoder in the middle of a track: the samples that it has behind it, and the picture of the last one. -/
structure Decoder where
  next : Nat := 0
  state : Codecs.Av1.State
  /-- The number of the entry by which it decodes. -/
  entry : Nat := 0
  /-- What the stream itself says of its light, its configuration and then its samples. -/
  light? : Option (Nat × Nat) := none
  /-- None when nothing has been decoded. -/
  last? : Option Codecs.Frame := none
deriving Inhabited

/-- One that starts with a sample. -/
def Decoder.start (first : Nat) (limits : Limits) : Decoder :=
  let limits : Codecs.Av1.Limits := match limits.pixels with
    | some most => { samples := most }
    | none => {}
  { next := first, state := Codecs.Av1.start {} .libraries limits }

namespace Pictures

/-- The next sample, decoded: its picture is the last one that it shows. Where the stream begins comes what the configuration has in front of it, and it begins at the first sample that is decoded and at each one that goes by another entry
than the one before (`av1-isobmff`, 2.3.4). When a picture is shown is said by the file alone: times in the stream count for nothing there. -/
def step (own : Pictures) (around : Around) (limits : Limits) (d : Decoder) : Except NoTrack Decoder := do
  let some sample := own.track.samples[d.next]? | throw .noPictures
  let some entry := own.entryOf sample | throw .unknown
  let data ← match own.track.bytes around.file around sample with
    | .ok data => pure data
    | .error why => throw (.noData d.next why)
  let data := if d.last?.isNone || d.entry != sample.entry then entry.header ++ data else data
  let decoded := Codecs.Av1.decode data d.state
  if let .limit _ := decoded.ended then throw (.limit .pixels)
  if decoded.ended != .done then throw (.codec d.next)
  let some frame := decoded.output.2.getLast? | throw (.codec d.next)
  -- An entry can say another size than its pictures have, and all three browsers show them (files 324 and 325): so the limits are for each of these, too.
  if let some why := limits.beyond? frame.width frame.height then throw (.limit why)
  -- What an OBU says of the light goes on until the next one says something else.
  return { next := d.next + 1, state := decoded.output.1, last? := some frame, entry := sample.entry, light? := Codecs.Av1.light? data <|> (if d.entry = sample.entry then d.light? else none) }

/-- What the media type of such a file says of a track, `av01.0.04M.10` (AV1's binding, section 5): by the first sequence header, which its configuration has or its first sample, and by the numbers of its `colr` box. -/
def codecs? (own : Pictures) (around : Around) : Option String := do
  let sample ← own.track.samples[0]?
  let entry ← own.entryOf sample
  let data := (own.track.bytes around.file around sample).toOption.getD .empty
  let header ← Codecs.Av1.sequence? entry.header <|> Codecs.Av1.sequence? data
  let box := (nclx? entry.properties).map fun own => ({ primaries := own.primaries, transfer := own.transfer, «matrix» := own.matrix, isFull := own.isFull } : Codecs.Signals)
  return (Codecs.Av1.Parameter.of header box).write

/-- A decoder behind a sample: it goes on from where it is, or begins with the last sample before it with which that can be done (ISO/IEC 14496-12, 8.6.2.1), whichever is nearer. [ISO/IEC
14496-12: 8.6.1.3.1/8; 8.6.6.1/5] -/
def upTo (own : Pictures) (around : Around) (limits : Limits) (sample : Nat) (d : Decoder) : Except NoTrack Decoder :=
  let first := (sample + 1).fold (init := 0) fun i _ found => if own.track.samples[i]?.any (·.isSync) then i else found
  let d := if d.next ≤ sample + 1 && first ≤ d.next && d.last?.isSome then d else .start first limits
  go (sample + 1 - d.next) d
where
  go : Nat → Decoder → Except NoTrack Decoder
    | 0, d => .ok d
    | steps + 1, d => do go steps (← own.step around limits d)

/-- The size that a track gives its pictures is in 65536ths of a pixel, and a picture has whole ones: how many is not said, and here it is the nearest number (`docs/open-points.md`). -/
def whole (n : Nat) : Nat := (n + 32768) / 65536

/-- How a picture lies by a matrix that only turns and mirrors it (ISO/IEC 23000-22, 7.4.3): by where the next pixel to the right goes from the first one, and the next one below. None for all others. How far all of it is moved
is not looked at: a picture alone is shown without what is empty around it (ISO/IEC 14496-12, 7.3.2). [ISO/IEC 14496-12: 7.3.2/12, 13] -/
def orientation? (own : Matrix) : Option Orientation :=
  let (x, y) := own.at_ 0 0
  let from_ (p q : Rat) : Rat × Rat := let (u, v) := own.at_ p q; (u - x, v - y)
  let (right, below) := (from_ 1 0, from_ 0 1)
  if (right, below) = ((1, 0), (0, 1)) then some {}
  else if (right, below) = ((0, 1), (-1, 0)) then some { quarters := 1 }
  else if (right, below) = ((-1, 0), (0, -1)) then some { quarters := 2 }
  else if (right, below) = ((0, -1), (1, 0)) then some { quarters := 3 }
  else if (right, below) = ((-1, 0), (0, 1)) then some { isFlipped := true }
  else if (right, below) = ((0, 1), (1, 0)) then some { quarters := 1, isFlipped := true }
  else if (right, below) = ((1, 0), (0, -1)) then some { quarters := 2, isFlipped := true }
  else if (right, below) = ((0, -1), (-1, 0)) then some { quarters := 3, isFlipped := true }
  else none

/-- The size that a track gives its pictures, in pixels, before its matrix turns them (ISO/IEC 14496-12, 8.3.2.3): none when it says only a shape, or nothing. [ISO/IEC 14496-12: 8.3.2.1/18;
8.3.2.3/43, 44] -/
def size? (own : Track) : Option (Nat × Nat) :=
  if own.isShape || whole own.width = 0 || whole own.height = 0 then none else some (whole own.width, whole own.height)

/-- How wide and how high a pixel is where the track says only which shape its pictures have, `width` to `height` in units that nobody knows (ISO/IEC 14496-12, 8.3.2.3, units 14 to 17): so many samples across and down get it. None when it
says a size, or nothing. Chromium and WebKit take these numbers for pixels, and Firefox doesn't look at them (file 296). -/
def shape? (own : Track) (across down : Nat) : Option (Nat × Nat) :=
  if own.isShape && 0 < own.width && 0 < own.height then some (own.width * down, own.height * across) else none

/-- The output picture of a sample from its frame, without its transparency (ISO/IEC 23000-22, 6.6). What its entry says of colors goes before what the frame says (ISO/IEC 14496-12, 12.1.5.1); of its light the stream goes first, `said?`, for the box
doesn't say that it stands above that (`av1-isobmff`, 2.3.4). [ISO/IEC 14496-12: 7.3.2/10; 8.3.2.1/23, 28, 30 to 32, 34; 12.1.4.1/26; 12.1.5.1/1; 12.1.6.1/1] -/
def output (own : Pictures) (sample : Nat) (frame : Codecs.Frame) (said? : Option (Nat × Nat) := none) : Except NoTrack Item := do
  let some entry := (own.track.samples[sample]?).bind own.entryOf | throw .unknown
  let image := Image.ofFrame frame
  let whole := Laid.whole image.width image.height
  let some l := (match first entry.properties fun | .aperture own => some own | _ => none with
    | none => some whole
    | some own => do return whole.cropped (← (← own).crop? image.width image.height)) | throw .wrong
  let l := { l with orientation := own.orientation }
  return {
    image := if l = whole then image else image.laid l
    colors := (nclx? entry.properties).elim (Nclx.known { primaries := frame.signals.primaries, transfer := frame.signals.transfer, «matrix» := frame.signals.matrix, isFull := frame.signals.isFull }) (·.known)
    -- [av1codecconfigurationbox-semantics/requirement-14/1, 2]
    profile := profile? entry.properties, light := said? <|> light? entry.properties
    -- A track's shape goes before that of a pixel, as its size does (ISO/IEC 14496-12, 8.3.2.1, units 18, 23 and 24).
    aspect := own.orientation.aspect ((shape? own.track l.part.width l.part.height <|> aspect? entry.properties).getD (1, 1)), size? := (size? own.track).map fun (w, h) => own.orientation.size w h }

end Pictures

/-! ## A sequence -/

/-- A track with the one that is its transparency. -/
structure Sequence where
  color : Pictures
  alpha : Option Pictures := none
  /-- Whether the colors are multiplied by the transparency (6.9.1). -/
  isPremultiplied : Bool := false
  /-- How many units of the movie are a second. -/
  scale : Nat
deriving Inhabited

namespace Sequence

/-- What is shown one after the other, and for how many seconds. -/
def parts (own : Sequence) : List Part := own.color.track.timeline own.scale

/-- Whether its pictures are meant one after the other by their times: without an edit list they are, and with one that plays more than one of them (7.3). -/
def isTimed (own : Sequence) : Bool := own.color.track.edits.isNone || 1 < ((own.parts.filterMap (·.sample)).foldl (fun all one => if all.contains one then all else one :: all) []).length

/-- The pictures in their order, for a sequence that is not meant so: all of them, and their times count for nothing (7.3). -/
def gallery (own : Sequence) : List Nat := own.color.track.spans.map (·.1)

/-- Decoders in the middle of a sequence. -/
structure State where
  color : Decoder
  alpha : Decoder
deriving Inhabited

def State.start (limits : Limits) : State := ⟨.start 0 limits, .start 0 limits⟩

/-- The picture of a sample with its transparency, or no picture for it. The transparency is the one of the time at which the sample is decoded, whenever the two are shown: the times
of `stts` say which belong together (7.5.3.1). -/
def picture (own : Sequence) (around : Around) (limits : Limits) (sample : Nat) (s : State) : Except NoTrack (Item × State) := do
  let color ← own.color.upTo around limits sample s.color
  let some frame := color.last? | throw (.codec sample)
  let out ← own.color.output sample frame color.light?
  let time : Rat := ((own.color.track.samples[sample]?.map (·.decoded)).getD 0 : Nat) / (own.color.track.timescale : Rat)
  match own.alpha.bind fun all => (all.track.parallel? time).map (all, ·) with
  | none => return (out, { s with color })
  | some (all, other) =>
    let alpha ← all.upTo around limits other s.alpha
    let some frame := alpha.last? | throw (.codec other)
    return (out.withAlpha (← all.output other frame) own.isPremultiplied, ⟨color, alpha⟩)

end Sequence

/-! ## Files -/

/-- What somebody asks a file for (ISO/IEC 23000-22, 6.6). -/
inductive Asked where
  /-- Whatever it has first. -/
  | any
  /-- One picture. -/
  | still
  /-- A track. -/
  | moving
  | item (id : Nat)
  | track (id : Nat)
deriving Repr, DecidableEq, Inhabited

/-- A file by its boxes. -/
structure File where
  brands : FileType
  around : Around
  /-- Its items, or why it has none. -/
  items : Except Stop Source
  /-- Its tracks, if it has a `MovieBox`. -/
  movie : Option Movie
  profile : Profile := .text
  limits : Limits := {}

/-- Read a file. It names one of the two brands of AVIF, for images and for sequences (AVIF 7). -/
def open_ (file : ByteArray) (profile : Profile := .text) (limits : Limits := {}) : Except Stop File := do
  let all := (fileBoxes file).all
  let some brands := fileType? file all | throw .brand
  let items := source file profile limits
  let brands := (items.toOption.map (·.brands)).getD brands
  if !brands.has "avif" && !brands.has "avis" then throw .brand
  -- [ISO/IEC 23008-12: 10.3.1.2/2]
  return { brands, around := { file }, items, movie := fullMovie? file all (limits.frames.getD (2 ^ 32)), profile, limits }

namespace File

/-- Handlers of tracks with pictures: sequences, videos and what belongs to one (7.2.2; ISO/IEC 14496-12, 12.1.1). [ISO/IEC 14496-12: 12.1.1/1, 2] -/
def isVisual (own : Track) : Bool := [code "pict", code "vide", code "auxv"].contains own.handler

/-- The pictures of a track, when every sample has an entry of a type that is known here, with its configuration (`av1-isobmff`, 2.2.4), and none is larger than the limits. An entry says how many samples a picture has
(ISO/IEC 14496-12, 12.1.3.1). [ISO/IEC 14496-12: 8.3.2.1/20; 8.5.2.1/8; 12.1.3.1/5] -/
def pictures (f : File) (m : Movie) (own : Track) : Except NoTrack Pictures := do
  if !isVisual own then throw .noPictures
  if let some why := own.noSamples then throw (.noSamples why)
  if own.samples.isEmpty then throw .noPictures
  if own.timescale = 0 then throw .wrong
  -- [av1sampleentry-definition/data-1]
  let isKnown (one : Entry) : Bool := one.type = code "av01" && (configuration? one.properties).isSome
  let some orientation := (do Pictures.orientation? ((← own.matrix).then_ (← m.matrix))) | throw .wrong
  let out : Pictures := { track := own, entries := (own.entries.map fun box => (entry? box f.around.file).filter isKnown).toArray, orientation }
  if out.track.samples.any fun one => (out.entryOf one).isNone then throw .unknown
  if let some why := out.track.samples.findSome? fun one => (out.entryOf one).bind fun one => f.limits.beyond? one.width one.height then throw (.limit why)
  return out

/-- Which track is the transparency of one: of those that refer to it as auxiliary the first one with an entry that says so (7.5.3.1, 7.5.3.4, 6.9.1). [ISO/IEC 14496-12: 7.3.3/4; 8.3.3.3/22;
12.1.1/4] -/
def alphaOf? (f : File) (m : Movie) (own : Track) : Option Track := m.tracks.find? fun other =>
  other.isEnabled && isVisual other && (other.refersTo "auxl").contains own.id &&
    (other.entries.head?.bind (entry? · f.around.file)).any fun one => one.auxiliary.any fun type => f.profile.alpha.any (·.toUTF8 == type)

/-- A track by its number, with its transparency. -/
def sequence (f : File) (id : Nat) : Except NoTrack Sequence := do
  let some m := f.movie | throw .missing
  let some own := m.tracks.find? fun one => one.id = id && one.isEnabled | throw .missing
  if m.timescale = 0 then throw .wrong
  let color ← f.pictures m own
  match f.alphaOf? m own with
  | none => return { color, scale := m.timescale }
  | some other => return { color, alpha := some (← f.pictures m other), isPremultiplied := (own.refersTo "prem").contains other.id, scale := m.timescale }

/-- What is shown of a file. -/
inductive Chosen where
  | item (id : Nat) (own : Item)
  | sequence (id : Nat) (own : Sequence)
deriving Inhabited

/-- One entity: an item, or a track where no item has the number (ISO/IEC 14496-12, 8.15.3.3). [ISO/IEC 14496-12: 8.15.1/4; 8.15.3.3/7, 8] -/
def entity (f : File) (asked : Asked) (id : Nat) : Except Stop Chosen :=
  let item := do
    let s ← f.items
    -- What is hidden is shown to whoever asks for it by its number, and to nobody else (ISO/IEC 23008-12, 6.4.2).
    if !s.profile.showsHidden && !(asked matches .item _) && (s.own.infoOf[id]?).any (·.isHidden) then throw (Stop.hidden id)
    return Chosen.item id (← s.withAlpha s.steps id)
  let track := match f.sequence id with
    | .ok own => .ok (.sequence id own)
    | .error why => .error (.track id why)
  let isItem := match f.items with
    | .ok s => s.own.infoOf.contains id
    | .error _ => false
  match asked with
  | .still | .item _ => item
  | .moving | .track _ => track
  | .any => if isItem then item else track

/-- The first of some that can be shown. Those that a reader does not know, or that are beyond its limits, are passed over (ISO/IEC 23000-22, 6.6). -/
def firstOf (f : File) (asked : Asked) : List Nat → Stop → Except Stop Chosen
  | [], why => .error why
  | id :: more, _ => match f.entity asked id with
    | .ok own => .ok own
    | .error why => if why.isPassedOver then f.firstOf asked more why else .error why

/-- The tracks that can be shown by themselves, in the order of the file: those with pictures that are not there for another one (7.5.2, 7.5.3.1). When a file says of some that they are for that, it is only these
(ISO/IEC 14496-12, 8.3.2.1). [ISO/IEC 14496-12: 8.3.2.1/6, 8, 12, 13; 8.3.3.3/20; 12.1.1/3] -/
def candidates (f : File) : List Nat :=
  let all := ((f.movie.map (·.tracks)).getD []).filter fun own =>
    own.isEnabled && isVisual own && own.handler != code "auxv" && (own.refersTo "auxl").isEmpty && (own.refersTo "thmb").isEmpty
  let said := all.filter (·.isInMovie)
  (if said.isEmpty then all else said).map (·.id)

/-- What is shown of a file (ISO/IEC 23000-22, 6.6). Of a group of alternatives with the primary item it is the first one that can be read; and without such a group the primary item, or a track if somebody asks for one. A hidden item is
not shown, also where it is the primary one, which it must not be (ISO/IEC 23008-12, 6.4.2); browsers show that one (`Profile.showsHidden`). [ISO/IEC 14496-12: 8.3.2.3/32; 8.15.3.1/6, 7] -/
def choose (f : File) (asked : Asked) : Except Stop Chosen := do
  match asked with
  | .item id | .track id => f.entity asked id
  | _ =>
    let group : Option (List Nat) := do
      let s ← f.items.toOption
      let primary ← s.own.primary
      guard s.profile.hasAlternatives
      let all := (← s.own.groups.find? fun (one : Group) => one.type = code "altr" && one.entities.contains primary).entities
      -- A group without a track says nothing to somebody who asks for one (file 327).
      guard (asked != .moving || all.any fun id => f.movie.any (·.tracks.any (·.id = id)))
      return all
    match group with
    | some all => f.firstOf asked all (.noImage 0)
    | none => match asked with
      | .moving => f.firstOf asked f.candidates (.track 0 .missing)
      | _ =>
        let some primary := (← f.items).own.primary | throw Stop.noPrimary
        f.entity .still primary

/-- What an image element asks for in all three browsers: a sequence where that is the first brand of the file, and the still picture of every other one (files 221, 222 and 224 of `tests/profiles/heif/features.txt`). -/
def ofElement (f : File) : Asked := if f.brands.major = code "avis" then .moving else .still

end File

end Heif
