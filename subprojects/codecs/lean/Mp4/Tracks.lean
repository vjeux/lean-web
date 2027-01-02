import Mp4.Items
import Std.Data.HashSet

/-!
# Tracks (ISO/IEC 14496-12, 8.2 to 8.7)

A movie has tracks, and a track has samples one after the other: the bytes of each, when it's decoded and when it's shown. A file says that in tables of runs, which `Box.track?` writes out. `Track.timeline` is what of
a track is shown and for how long, by its edits. Samples can also come in movie fragments (8.8), which `Mp4.Fragments` adds.
-/

namespace Mp4

open Raster Raster.Sdl Gen.Iso14496_12

/-! ## Matrices (7.3.2) -/

/-- A transformation of the plane: `(p, q)` goes to `(a·p + c·q + x, b·p + d·q + y)`. The last column of the text's matrix is 0, 0 and 1 in all headers. [ISO/IEC 14496-12: 7.3.2/1] -/
structure Matrix where
  a : Rat := 1
  b : Rat := 0
  c : Rat := 0
  d : Rat := 1
  x : Rat := 0
  y : Rat := 0
deriving Repr, DecidableEq, Inhabited

namespace Matrix

/-- The nine numbers of a header, row by row, in 65536ths but for the last column, whose are in 2³⁰ths. None when that column is another one, or numbers are missing. [ISO/IEC 14496-12:
7.3.2/14, 15] -/
def of? : List Int → Option Matrix
  | [a, b, u, c, d, v, x, y, w] =>
    let own (n : Int) : Rat := (n : Rat) / 65536
    if u = 0 && v = 0 && w = 2 ^ 30 then some ⟨own a, own b, own c, own d, own x, own y⟩ else none
  | _ => none

/-- Where a place goes. X grows to the right and Y down. [ISO/IEC 14496-12: 7.3.2/3 to 9] -/
def at_ (own : Matrix) (p q : Rat) : Rat × Rat := (own.a * p + own.c * q + own.x, own.b * p + own.d * q + own.y)

/-- One and then another: that of a track, and then that of its movie. [ISO/IEC 14496-12: 7.3.2/11; 8.3.2.1/36] -/
def then_ (own next : Matrix) : Matrix where
  a := own.a * next.a + own.b * next.c
  b := own.a * next.b + own.b * next.d
  c := own.c * next.a + own.d * next.c
  d := own.c * next.b + own.d * next.d
  x := own.x * next.a + own.y * next.c + next.x
  y := own.x * next.b + own.y * next.d + next.y

/-- spec 068 FR1 (7.3.2): a place goes through both of them. -/
theorem at_then (own next : Matrix) (p q : Rat) : (own.then_ next).at_ p q = next.at_ (own.at_ p q).1 (own.at_ p q).2 := by
  simp only [at_, then_, Prod.mk.injEq]
  constructor <;> grind

end Matrix

/-! ## What there is -/

/-- A sample: one picture, or what sounds for a short time. All times are in units of its track. -/
structure Sample where
  /-- Which entry of the `SampleDescriptionBox` says how it is coded, from 1. -/
  entry : Nat
  /-- Where it begins in what the data reference of its entry names (8.7.5.1). -/
  offset : Nat
  size : Nat
  /-- When it's decoded: behind all samples before it (8.6.1.2.1). -/
  decoded : Nat
  duration : Nat
  /-- When it is shown: so much later or earlier (8.6.1.3.1). None for one that is only there for others, whose offset is the least number there is (8.6.1.1). -/
  shown : Option Int
  /-- Whether decoding can begin with it (8.6.2). -/
  isSync : Bool
  /-- The number of the movie fragment that it came with (8.8.5). -/
  fragment : Option Nat := none
deriving Repr, DecidableEq, Inhabited

/-- A part of what a track shows (8.6.6.3). -/
structure Edit where
  /-- In units of the movie. -/
  duration : Nat
  /-- From when on in the media, in units of the track. None for a pause. -/
  time : Option Int
  /-- How fast: 1 as it was made, and 0 for one point in time that stays. -/
  rate : Rat := 1
deriving Repr, DecidableEq, Inhabited

/-- Why a track has no samples. -/
inductive NoSamples where
  /-- A box that has to be there is not, or says something else than its text allows. -/
  | table (type : String)
  /-- There are more than somebody wants. -/
  | tooMany
deriving Repr, DecidableEq

/-- [ISO/IEC 14496-12: 7.4/1] -/
structure Track where
  id : Nat
  /-- Whether it is there at all for a player, and whether it is shown by itself (8.3.2.3). -/
  isEnabled : Bool := true
  isInMovie : Bool := true
  /-- In units of the movie. None if nobody knows it, or if it never ends. -/
  duration : Option Nat := none
  /-- Where its pictures go in the movie. None for numbers that are no such matrix. -/
  matrix : Option Matrix := some {}
  /-- The size at which it is shown, in 65536ths of a pixel (8.3.2.3). -/
  width : Nat := 0
  height : Nat := 0
  /-- Whether these are no pixels, and only say how wide it is for its height. -/
  isShape : Bool := false
  /-- Which tracks it refers to, by types (8.3.3). -/
  references : List (Nat × List Nat) := []
  /-- How many of its units are a second (8.4.2.3). -/
  timescale : Nat
  /-- What it is: `vide`, `soun`, `pict` and others (8.4.3). -/
  handler : Nat
  sources : List Source := []
  /-- Its sample entries: how samples are coded, and more, by the codec (8.5.2). -/
  entries : List Box := []
  /-- None without an `EditListBox`. -/
  edits : Option (List Edit) := none
  /-- Whether the edits are repeated (8.6.6.1). -/
  isRepeated : Bool := false
  /-- In the order in which they are decoded. -/
  samples : Array Sample := #[]
  /-- Behind how many samples there is time without any, which only fragments say (8.8.7.1). -/
  pauses : List Nat := []
  /-- Whether the least offset says that a sample is not shown. -/
  hides : Bool := true
  /-- Why there are none, if the tables of the file do not say it. -/
  noSamples : Option NoSamples := none
deriving Inhabited

structure Movie where
  /-- How many of its units are a second (8.2.2.3). -/
  timescale : Nat
  duration : Option Nat := none
  /-- Where all of it goes. -/
  matrix : Option Matrix := some {}
  tracks : List Track := []
deriving Inhabited

/-! ## The tables of samples -/

/-- Runs written out for so many samples (8.6.1.2, 8.6.1.3). None when they are for fewer. What is behind the last sample is for none. [ISO/IEC 14496-12: 8.6.1.2.1/4] -/
def expanded {α : Type} (count : Nat) (runs : List (Nat × α)) : Option (Array α) :=
  let out := runs.foldl (init := (#[] : Array α)) fun out (length, a) => out ++ Array.replicate (min length (count - out.size)) a
  if out.size = count then some out else none

/-- How many samples each chunk has, and which entry says how they are coded, for so many chunks: a run goes to where the next one begins, and the last one to the end (8.7.4.1). The runs are the first chunk, from 1 on, and these
two numbers. None when the first run does not begin with the first chunk, or one does not begin behind the one before it. A movie whose samples are all in fragments has no chunks here, and no runs.
[ISO/IEC 14496-12: 8.7.4.1/4, 6 to 8] -/
def chunksOf (count : Nat) (runs : List (Nat × Nat × Nat)) : Option (Array (Nat × Nat)) :=
  let starts := runs.map (·.1)
  let nexts := starts.drop 1
  if count = 0 && runs.isEmpty then some #[]
  else if starts.head? != some 1 || (starts.zip nexts).any fun (a, b) => b ≤ a then none
  else some ((runs.zip (nexts ++ [count + 1])).foldl (init := #[]) fun out ((_, own), next) => out ++ Array.replicate (min next (count + 1) - 1 - out.size) own)

/-- Where each sample is, by the chunks with their places and by the sizes: the entry, the place and the size (8.7.4, 8.7.5). The samples of a chunk are one behind the other. None when there is no chunk for one.
[ISO/IEC 14496-12: 8.7.5.1/2] -/
def placesOf (chunks : Array ((Nat × Nat) × Nat)) (sizes : Array Nat) : Option (Array (Nat × Nat × Nat)) :=
  let out := chunks.foldl (init := (#[] : Array (Nat × Nat × Nat))) fun out ((samples, entry), offset) =>
    ((sizes.extract out.size (out.size + samples)).foldl (init := (out, offset)) fun (out, at_) size => (out.push (entry, at_, size), at_ + size)).1
  if out.size = sizes.size then some out else none

/-- The least number of 32 bits: what an offset says of a sample that is not shown (8.6.1.1). [ISO/IEC 14496-12: 8.6.1.1/16] -/
def leastOffset : Int := -2 ^ 31

/-- Whether that offset says so in a track with such a table. In one with pictures the table has to have a `CompositionToDecodeBox` besides, whose least offset is another one (ISO/IEC 23008-12, 7.3); for others that is only
recommended (8.6.1.1). That the offsets are of version 1 needs no question, for those of version 0 have no sign. [ISO/IEC 14496-12: 8.6.1.1/15, 17] -/
def hidesBy (handler : Nat) (all : List Box) (data : ByteArray) : Bool := handler != code "pict" ||
  ((read? all data "cslg" CompositionToDecodeBox).bind fun (_, own) => own.get? CompositionToDecodeBox.leastDecodeToDisplayDelta).any (leastOffset < ·)

/-- When a sample is shown that is decoded at a time, by its offset. -/
def shownAt (hides : Bool) (decoded : Nat) (later : Int) : Option Int := if hides && later = leastOffset then none else some (decoded + later)

/-- What the first table of a type says whose version the text has, or that it is missing. -/
def tableOf (all : List Box) (data : ByteArray) (type : String) (class_ : Class) : Except NoSamples Fields := match read? all data type class_ with
  | some (_, own) => .ok own
  | none => .error (.table type)

/-- What a table gives, or that it says something else than it can. -/
def orWrong {α : Type} (type : String) : Option α → Except NoSamples α
  | some a => .ok a
  | none => .error (.table type)

/-- The size of each sample, from the one of two boxes that is there, and so how many samples there are (8.7.3.1, units 1, 2, 4, 5 and 8). `stsz` has one size for all, or with 0 a table of them (8.7.3.2.2, units 2 to 7). `stz2` has a
table of numbers with 4, 8 or 16 bits, two of 4 in a byte, the first one in its upper half (8.7.3.3.2, units 2 to 5). Both have the version 0 only (8.7.3.2.2, unit 1; 8.7.3.3.2, unit 1).
[ISO/IEC 14496-12: 8.7.3.1/2, 4, 5, 8; 8.7.3.2.2/1 to 7; 8.7.3.3.2/1 to 5] -/
def sizesOf (all : List Box) (data : ByteArray) (most : Nat) : Except NoSamples (Array Nat) := do
  let sizes ← match known? all data "stz2" CompactSampleSizeBox with
    | some _ =>
      let own ← tableOf all data "stz2" CompactSampleSizeBox
      if ![4, 8, 16].contains (own.get CompactSampleSizeBox.field_size) then throw (.table "stz2")
      pure ((own.get CompactSampleSizeBox.i).map (·.get CompactSampleSizeBox.entry_size)).toArray
    | none =>
      let own ← tableOf all data "stsz" SampleSizeBox
      let count := own.get SampleSizeBox.sample_count
      if most < count then throw .tooMany
      let size := own.get SampleSizeBox.sample_size
      pure (if size = 0 then ((own.get SampleSizeBox.i).map (·.get SampleSizeBox.entry_size)).toArray else Array.replicate count size)
  if most < sizes.size then throw .tooMany
  return sizes

/-- How long each of so many samples is: how much later the next one is decoded (8.6.1.1, units 1 and 2), from a table that has to be there (8.6.1.2.1, units 1, 2, 4 and 5). Each run says how many samples it is for, and their
duration in units of the track (8.6.1.2.3, units 1 to 4). [ISO/IEC 14496-12: 8.6.1.1/1, 2; 8.6.1.2.1/1, 2; 8.6.1.2.3/1 to 4] -/
def durationsOf (all : List Box) (data : ByteArray) (count : Nat) : Except NoSamples (Array Nat) := do
  let own ← tableOf all data "stts" TimeToSampleBox
  orWrong "stts" (expanded count ((own.get TimeToSampleBox.i).map fun run => (run.get TimeToSampleBox.sample_count, run.get TimeToSampleBox.sample_delta)))

/-- How much later than it is decoded each of so many samples is shown (8.6.1.1, units 1 and 3; 8.6.1.3.1, units 1 and 2), from runs like those of the durations (8.6.1.3.3, units 1 to 4). The numbers have a sign in version 1, and
none in version 0 (8.6.1.3.1, units 3 and 4). Without the box all of them are 0 (8.6.1.1, unit 4). [ISO/IEC 14496-12: 8.6.1.1/3, 4; 8.6.1.3.1/1 to 4; 8.6.1.3.3/1 to 4] -/
def offsetsOf (all : List Box) (data : ByteArray) (count : Nat) : Except NoSamples (Array Int) := match known? all data "ctts" CompositionOffsetBox with
  | none => .ok (Array.replicate count 0)
  | some _ => do
    let own ← tableOf all data "ctts" CompositionOffsetBox
    -- The loop stands in a condition by the version, whose record has no name.
    let runs := (own.filterMap fun (name, value) => if name.isEmpty then some value.fields else none).flatMap fun inside => inside.get CompositionOffsetBox.i
    orWrong "ctts" (expanded count (runs.map fun run => (run.get CompositionOffsetBox.sample_count, run.get CompositionOffsetBox.sample_offset)))

/-- Where each chunk begins, from one of two boxes: one has 32 bits for a place, and the other one 64 (8.7.5.1, units 1, 3 and 5; 8.7.5.3, units 1 to 3). [ISO/IEC 14496-12: 8.7.5.1/3, 5;
8.7.5.3/1 to 3] -/
def chunkPlacesOf (all : List Box) (data : ByteArray) : Except NoSamples (Array Nat) := match known? all data "co64" ChunkLargeOffsetBox with
  | some _ => return (((← tableOf all data "co64" ChunkLargeOffsetBox).get ChunkLargeOffsetBox.i).map (·.get ChunkLargeOffsetBox.chunk_offset)).toArray
  | none => return (((← tableOf all data "stco" ChunkOffsetBox).get ChunkOffsetBox.i).map (·.get ChunkOffsetBox.chunk_offset)).toArray

/-- The runs of chunks, as `chunksOf` has them, from a table that has to be there (8.7.4.1, unit 1; 8.7.4.3, units 1 to 5). [ISO/IEC 14496-12: 8.7.4.3/1 to 5] -/
def chunkRunsOf (all : List Box) (data : ByteArray) : Except NoSamples (List (Nat × Nat × Nat)) := return ((← tableOf all data "stsc" SampleToChunkBox).get SampleToChunkBox.i).map fun run =>
  (run.get SampleToChunkBox.first_chunk, run.get SampleToChunkBox.samples_per_chunk, run.get SampleToChunkBox.sample_description_index)

/-- The samples with which decoding can begin, by their numbers from 1 on (8.6.2.1, units 1 and 2; 8.6.2.3, units 1, 2 and 4). With an empty table it is none (8.6.2.3, unit 3). Without the box it is every one (8.6.2.1, unit 4;
8.5.1.1, units 9 and 11), and then there is nothing here. [ISO/IEC 14496-12: 8.5.1.1/9, 11; 8.6.2.1/2, 4; 8.6.2.3/1 to 4] -/
def syncOf (all : List Box) (data : ByteArray) : Except NoSamples (Option (Std.HashSet Nat)) := match known? all data "stss" SyncSampleBox with
  | none => .ok none
  | some _ => return some (.ofList (((← tableOf all data "stss" SyncSampleBox).get SyncSampleBox.i).map (·.get SyncSampleBox.sample_number)))

/-- The samples of a `SampleTableBox`, if there are no more than so many: where each one is, when it is decoded and shown, and whether decoding can begin with it (8.5.1.1, units 1 and 3). Without any box in it the track refers to no
data, and has none (unit 4). Else the entries, the sizes, the runs of chunks and their places have to be there (unit 5), and the durations (8.6.1.2.1, unit 1). The first sample is decoded at 0, and each other one behind all before it
(7.4, units 2 and 3; 8.6.1.1, unit 23). It is shown by its offset from there (7.4, units 6 and 12). [ISO/IEC 14496-12: 7.4/2, 3, 6, 12; 8.5.1.1/3 to 5; 8.5.1.2/1; 8.6.1.1/23; 8.6.1.2.1/5] -/
def samplesOf (all : List Box) (data : ByteArray) (most : Nat) (hides : Bool := true) : Except NoSamples (Array Sample) := do
  if all.isEmpty then return #[]
  if (known? all data "stsd" SampleDescriptionBox).isNone then throw (.table "stsd")
  let sizes ← sizesOf all data most
  let durations ← durationsOf all data sizes.size
  let offsets ← offsetsOf all data sizes.size
  let chunks ← chunkPlacesOf all data
  -- [brands/requirement-6]
  let runs ← chunkRunsOf all data
  let places ← orWrong "stsc" do placesOf ((← chunksOf chunks.size runs).zip chunks) sizes
  let sync ← syncOf all data
  let (out, _) := (places.zip (durations.zip offsets)).foldl (init := ((#[] : Array Sample), 0)) fun (out, decoded) ((entry, offset, size), duration, later) =>
    (out.push { entry, offset, size, decoded, duration, isSync := sync.all (·.contains (out.size + 1)), shown := shownAt hides decoded later }, decoded + duration)
  return out

/-! ## The boxes around them -/

/-- A duration: all bits are 1 where nobody knows it (8.2.2.3, 8.3.2.3). [ISO/IEC 14496-12: 8.2.2.3/10; 8.3.2.3/24] -/
def durationOf (version own : Nat) : Option Nat := if own = 2 ^ (if version = 1 then 64 else 32) - 1 then none else some own

/-- `elst` (8.6.6.2), and whether its edits are repeated. [ISO/IEC 14496-12: 8.6.6.1/1, 12, 13; 8.6.6.3/1, 4 to 8, 11 to 14] -/
def Box.edits? (own : Box) (data : ByteArray) : Option (List Edit × Bool) := do
  let fields ← own.read data EditListBox
  let edit (one : Fields) : Edit :=
    let time := one.get EditListBox.media_time
    { duration := one.get EditListBox.edit_duration, time := if time = -1 then none else some time
      rate := one.get EditListBox.media_rate_integer + ((one.get EditListBox.media_rate_fraction % 65536 : Int) : Rat) / 65536 }
  return ((fields.get EditListBox.i).map edit, own.flags data % 2 = 1)

/-- A `TrackBox` (8.3.1), with its samples if there are no more than so many. None if it has no header of its own, or none of its media. [ISO/IEC 14496-12: 8.3.1.1/1, 2, 5; 8.3.1.2/1;
8.3.2.1/1, 3; 8.3.2.3/1, 3 to 8, 14 to 17, 23, 37, 38; 8.3.3.1/2, 6, 8; 8.3.3.3/1, 3, 4; 8.4.1.1/1, 2; 8.4.1.2/1; 8.4.2.1/1, 2; 8.4.2.3/1, 6; 8.4.3.1/1 to 3; 8.4.3.3/1, 3; 8.4.4.1/1;
8.4.4.2/1; 8.5.2.1/1; 8.5.2.3/3; 8.6.5.1/1, 3, 4; 8.6.5.2/1] -/
def Box.track? (own : Box) (data : ByteArray) (most : Nat) : Option Track := do
  let inside := (own.inside data).all
  let (header, fields) ← read? inside data "tkhd" TrackHeaderBox
  let media := ((← first? inside "mdia").inside data).all
  let (_, mdhd) ← read? media data "mdhd" MediaHeaderBox
  let (_, hdlr) ← read? media data "hdlr" HandlerBox
  let information := ((first? media "minf").map (·.inside data |>.all)).getD []
  let table? := (first? information "stbl").map (·.inside data |>.all)
  let flags := header.flags data
  let hides := hidesBy (hdlr.get HandlerBox.handler_type) (table?.getD []) data
  let edits := (first? inside "edts").bind fun box => (known? (box.inside data).all data "elst" EditListBox).bind (·.edits? data)
  let track : Track := {
    id := fields.get TrackHeaderBox.track_ID, isEnabled := flags % 2 = 1, isInMovie := flags / 2 % 2 = 1
    duration := durationOf (header.version data) (fields.get TrackHeaderBox.duration)
    matrix := Matrix.of? ((fields.get TrackHeaderBox.matrix).filterMap OfValue.of?), width := fields.get TrackHeaderBox.width, height := fields.get TrackHeaderBox.height
    isShape := flags / 8 % 2 = 1
    references := ((first? inside "tref").map fun box => (box.inside data).all.filterMap fun one =>
      (one.read data TrackReferenceTypeBox { numbers := [("reference_type", one.type)] }).map fun own => (one.type, numbers (own.get TrackReferenceTypeBox.track_IDs))).getD []
    timescale := mdhd.get MediaHeaderBox.timescale, handler := hdlr.get HandlerBox.handler_type
    sources := ((first? information "dinf").map (·.sources data)).getD []
    -- The entries stand behind their number (8.5.2.2, 8.5.2.3).
    entries := ((known? (table?.getD []) data "stsd" SampleDescriptionBox).map fun box => (box.inside data 8).all.take (bigEndian data (box.payload + 4) 4)).getD []
    edits := edits.map (·.1), isRepeated := edits.any (·.2), hides }
  return match table?.elim (.error (.table "stbl")) (samplesOf · data most hides) with
    | .ok samples => { track with samples }
    | .error why => { track with noSamples := some why }

/-- The movie of a file by its outermost boxes (8.2.1), with the samples of each track that has no more than so many. [ISO/IEC 14496-12: 7.2.1/4; 8.2.1.1/1, 2; 8.2.1.2/1; 8.2.2.1/1, 2;
8.2.2.3/1, 6, 8, 14; 8.3.1.1/3] -/
def movie? (data : ByteArray) (all : List Box) (most : Nat) : Option Movie := do
  let inside := ((← first? all "moov").inside data).all
  let (header, fields) ← read? inside data "mvhd" MovieHeaderBox
  return {
    timescale := fields.get MovieHeaderBox.timescale, duration := durationOf (header.version data) (fields.get MovieHeaderBox.duration)
    matrix := Matrix.of? ((fields.get MovieHeaderBox.matrix).filterMap OfValue.of?)
    tracks := (ofType inside "trak").filterMap (·.track? data most) }

/-! ## What is shown when -/

/-- A part of what a track shows: a sample by its place among all, or nothing, and for how many seconds. -/
structure Part where
  sample : Option Nat
  seconds : Rat
deriving Repr, DecidableEq, Inhabited

/-- What is shown from one time of the media to another, in units of the track: the samples that are shown between them, each as long as that, and nothing in front of the first one, behind the last one and where there is none.
[ISO/IEC 14496-12: 8.6.1.3.1/11; 8.6.6.1/4, 7] -/
def between (spans : List (Nat × Int × Int)) (start stop : Rat) : List (Option Nat × Rat) :=
  let part (sample : Option Nat) (a b : Rat) : List (Option Nat × Rat) := let length := min b stop - max a start; if 0 < length then [(sample, length)] else []
  match spans.head?, spans.getLast? with
  | some (_, first, _), some (_, _, last) =>
    let nexts : List Rat := (spans.drop 1).map fun (_, a, _) => (a : Rat)
    part none start first ++ ((spans.zip (nexts ++ [(last : Rat)])).flatMap fun ((i, a, b), next) => part (some i) a b ++ part none b next) ++ part none last stop
  | _, _ => part none start stop

/-- What an edit shows in so many seconds (8.6.6.1, 8.6.6.3): a pause, one point in time that stays, or a part of the media, faster or slower. A rate below 0 shows the same part backwards (ISO/IEC 23000-22, 8.6). `timescale` is how many units
of the track are a second. [ISO/IEC 14496-12: 8.3.2.1/5; 8.6.5.1/6; 8.6.6.1/3, 10] -/
def Edit.parts (own : Edit) (seconds : Rat) (spans : List (Nat × Int × Int)) (timescale : Nat) : List Part :=
  match own.time with
  | none => [⟨none, seconds⟩]
  | some time =>
    if own.rate = 0 then [⟨(spans.find? fun (_, a, b) => a ≤ time && time < b).map (·.1), seconds⟩]
    else
      let speed : Rat := timescale * if own.rate < 0 then -own.rate else own.rate
      let all := (between spans time (time + seconds * speed)).map fun (sample, length) => ({ sample, seconds := length / speed } : Part)
      if own.rate < 0 then all.reverse else all

/-! ## A track -/

namespace Track

/-- Which tracks it refers to by a type (8.3.3.1). [ISO/IEC 14496-12: 8.3.3.1/7] -/
def refersTo (own : Track) (type : String) : List Nat := (own.references.lookup (code type)).getD []

/-- The bytes of a sample: in what the data reference of its entry names (8.5.2.3, 8.7.2.1). [ISO/IEC 14496-12: 7.3.1/8; 8.1.1.1/5; 8.5.1.1/7; 8.5.2.3/5 to 7; 8.7.2.1/3, 4; 8.7.4.3/6;
8.7.5.1/6, 9; 8.7.5.3/4, 5; 8.8.4.1/4, 5] -/
def bytes (own : Track) (data : ByteArray) (around : Around) (sample : Sample) : Except NoData ByteArray := do
  let some entry := if sample.entry = 0 then none else own.entries[sample.entry - 1]? | throw .reference
  let some fields := entry.read data SampleEntry { numbers := [("format", entry.type)] } | throw .reference
  let index := fields.get SampleEntry.data_reference_index
  let some source := if index = 0 then none else own.sources[index - 1]? | throw .reference
  -- A place in this file is counted from its beginning, also in a fragment: `Growing.run` has added where that begins.
  let (file, origin, stop) ← { around with fragment := sample.fragment.map (0, ·) }.region source
  if stop < origin + sample.offset + sample.size then throw .range
  return file.extract (origin + sample.offset) (origin + sample.offset + sample.size)

/-- The last sample that is decoded at a time or before it, in seconds: the one that is parallel to a sample of another track (ISO/IEC 23008-12, 3.1.49). Samples stand in the order in which they are decoded, so half of what is
left goes away at each step. -/
def parallel? (own : Track) (seconds : Rat) : Option Nat := go (own.samples.size + 1) 0 own.samples.size
where
  go : Nat → Nat → Nat → Option Nat
    | 0, _, _ => none
    | steps + 1, low, high =>
      if high ≤ low then if low = 0 then none else some (low - 1)
      else
        let middle := (low + high) / 2
        if own.samples[middle]?.any fun one => (one.decoded : Rat) / own.timescale ≤ seconds then go steps (middle + 1) high else go steps low middle

/-- From when to when each sample is shown, in units of the track, the first one first: until the next one is, and the last one for its duration (8.6.1.4.1), as does one behind which comes time without samples (8.8.7.1).
[ISO/IEC 14496-12: 7.4/7; 8.8.6.1/7] -/
def spans (own : Track) : List (Nat × Int × Int) :=
  let all := (own.samples.toList.zipIdx.filterMap fun (one, i) => one.shown.map fun (at_ : Int) => (i, at_, at_ + (one.duration : Int))).mergeSort fun a b => a.2.1 ≤ b.2.1
  all.zip ((all.drop 1).map some ++ [none]) |>.map fun ((i, start, stop), next) => (i, start, match next with
    | none => stop
    | some (j, next, _) => if own.pauses.any fun n => i < n && n ≤ j then min stop next else next)

/-- How many seconds each edit takes, in a movie with so many units in a second. When the last one is no pause and has the duration 0, that stands for the duration of all samples together (8.6.6.1). The text says so of a movie
with fragments only, but an example of any movie needs it, too (8.6.6.4; `docs/open-points.md`). [ISO/IEC 14496-12: 8.6.6.1/19; 8.6.6.4/9] -/
def lasting (own : Track) (scale : Nat) (edits : List Edit) : List (Edit × Rat) := edits.zipIdx.map fun (edit, i) =>
  (edit, if edit.duration = 0 && edit.time.isSome && i + 1 = edits.length then ((own.samples.foldl (fun sum one => sum + one.duration) 0 : Nat) : Rat) / own.timescale else (edit.duration : Rat) / scale)

/-- What a track shows once, by its edits, in a movie with so many units in a second. Without edits it is all of the media, from the time 0 on (8.3.2.1). [ISO/IEC 14496-12: 7.4/8, 9;
8.3.2.1/4; 8.6.5.1/2, 5] -/
def timeline (own : Track) (scale : Nat) : List Part :=
  let spans := own.spans
  match own.edits with
  | some edits => (own.lasting scale edits).flatMap fun (edit, seconds) => edit.parts seconds spans own.timescale
  | none => (between spans 0 (((spans.getLast?.map (·.2.2)).getD 0 : Int) : Rat)).map fun (sample, length) => { sample, seconds := length / own.timescale }

/-- How often it shows that: once, or as often as the duration of the track asks for, which is no whole number perhaps. None if it is without end (8.6.6.1). [ISO/IEC 14496-12: 8.3.2.3/26;
8.6.6.1/15, 16] -/
def plays (own : Track) (scale : Nat) : Option Rat := match own.edits, own.isRepeated with
  | some edits, true => own.duration.map fun all =>
    let once := ((own.lasting scale edits).map (·.2)).sum
    if once = 0 then 1 else (all : Rat) / scale / once
  | _, _ => some 1

end Track

end Mp4
