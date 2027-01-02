import Mp4.Tracks

/-!
# Movie fragments (ISO/IEC 14496-12, 8.8)

A movie can go on behind its `MovieBox`: each `MovieFragmentBox` adds samples to some of its tracks, as a file has them that is written while it is made, or sent in parts. `fullMovie?` gives the movie with all of them, so
that nobody behind it has to know whether a sample came with a fragment.
-/

namespace Mp4

open Raster Raster.Sdl Gen.Iso14496_12

/-! ## Boxes whose flags say which fields they have -/

/-- The bits of `tf_flags` (8.8.7.1). [ISO/IEC 14496-12: 8.8.7.1/9 to 14] -/
def headerFields : List (String × Nat) :=
  [("base_data_offset", 0x1), ("sample_description_index", 0x2), ("default_sample_duration", 0x8), ("default_sample_size", 0x10), ("default_sample_flags", 0x20)]

/-- The bits of `tr_flags` (8.8.8.1). [ISO/IEC 14496-12: 8.8.8.1/10, 11, 14 to 17] -/
def runFields : List (String × Nat) :=
  [("data_offset", 0x1), ("first_sample_flags", 0x4), ("sample_duration", 0x100), ("sample_size", 0x200), ("sample_flags", 0x400), ("sample_composition_time_offset", 0x800)]

/-- The bit of a member, by the name of its field, or of the one that it has by either condition. -/
def bitOf? (bits : List (String × Nat)) : Member → Option Nat
  | .field one => bits.lookup one.name
  | .if_ _ (.field one :: _) _ => bits.lookup one.name
  | _ => none

/-- A `TrackFragmentHeaderBox` without the fields that it does not have. That flags say it stands only in the comments of the class (8.8.7.2, unit 1). -/
def Box.header? (own : Box) (data : ByteArray) : Option Fields :=
  let flags := own.flags data
  own.read data { TrackFragmentHeaderBox with body := TrackFragmentHeaderBox.body.filter fun one => (bitOf? headerFields one).all (flags &&& · != 0) }

/-- The members of a run or of its rows that a byte of its flags says are there, in the order of their bits. One that nobody here knows stands for a field, too, so that there are as many as there are bits (8.8.8.1, units 5 and 6). It
has 32 bits, as all others have, and is passed over. `first` is the number of the lowest bit of the byte. [ISO/IEC 14496-12: 8.8.8.1/6] -/
def byBits (flags first : Nat) (all : List Member) : List Member := ((List.range 8).filter fun i => flags.testBit (first + i)).map fun i =>
  (all.find? fun one => bitOf? runFields one == some (2 ^ (first + i))).getD (.field { kind := .unsigned (.number 32), name := "unknown" })

/-- A `TrackRunBox`, by its flags (8.8.8.2, unit 1): the lowest byte says which fields it has itself, and the next one which each of its rows has (8.8.8.1, unit 5). Rows with nothing in them take no bytes, however many there are
(8.8.8.3, unit 1). [ISO/IEC 14496-12: 8.8.8.1/5] -/
def Box.run? (own : Box) (data : ByteArray) : Option Fields :=
  let flags := own.flags data
  let (alone, rest) := TrackRunBox.body.span fun one => (bitOf? runFields one).isNone
  own.read data { TrackRunBox with body := alone ++ byBits flags 0 rest ++ rest.filterMap fun
    | .repeat_ row count => let row := byBits flags 8 row; if row.isEmpty then none else some (.repeat_ row count)
    | _ => none }

/-! ## What holds for samples that say nothing else -/

/-- It stands in the `TrackExtendsBox` of the track (8.8.3), and goes on in the header of each of its fragments. -/
structure Defaults where
  entry : Nat
  duration : Nat
  size : Nat
  flags : Nat
deriving Repr, DecidableEq, Inhabited

/-- `trex`, with the number of its track (8.8.3.2). [ISO/IEC 14496-12: 8.8.3.1/2; 8.8.3.3/11 to 14] -/
def Box.defaults? (own : Box) (data : ByteArray) : Option (Nat × Defaults) := (own.read data TrackExtendsBox).map fun all =>
  (all.get TrackExtendsBox.track_ID, {
    entry := all.get TrackExtendsBox.default_sample_description_index, duration := all.get TrackExtendsBox.default_sample_duration
    size := all.get TrackExtendsBox.default_sample_size, flags := all.get TrackExtendsBox.default_sample_flags })

/-- Those of a fragment (8.8.7.1). [ISO/IEC 14496-12: 8.8.6.1/4; 8.8.7.1/3; 8.8.7.3/2] -/
def Defaults.with_ (own : Defaults) (header : Fields) : Defaults where
  entry := (header.get? TrackFragmentHeaderBox.sample_description_index).getD own.entry
  duration := (header.get? TrackFragmentHeaderBox.default_sample_duration).getD own.duration
  size := (header.get? TrackFragmentHeaderBox.default_sample_size).getD own.size
  flags := (header.get? TrackFragmentHeaderBox.default_sample_flags).getD own.flags

/-- Whether decoding can begin with a sample of these flags: `sample_is_non_sync_sample` is 0 (8.8.3.1). [ISO/IEC 14496-12: 8.8.3.1/6, 8, 9] -/
def isSyncBy (flags : Nat) : Bool := !flags.testBit 16

/-! ## A track that grows -/

structure Growing where
  track : Track
  /-- When the next sample is decoded: behind all before it. -/
  decoded : Nat
deriving Inhabited

/-- A track as its `SampleTableBox` leaves it. -/
def Growing.of (track : Track) : Growing := { track, decoded := track.samples.foldl (fun sum one => sum + one.duration) 0 }

/-- With the samples of a `TrackRunBox` (8.8.8), whose data stand from a place of the file on, and the place behind them. The places of data that are in a box with a number are counted from there, which is `origin`.
[ISO/IEC 14496-12: 8.8.1.1/6; 8.8.3.3/7; 8.8.8.1/4, 18; 8.8.8.3/1, 3] -/
def Growing.run (own : Growing) (all : Fields) (defaults : Defaults) (fragment : Nat) (place : Int) (origin most : Nat) : Except NoSamples (Growing × Int) := do
  let count := all.get TrackRunBox.sample_count
  if most < own.track.samples.size + count then throw .tooMany
  let rows : Array Fields := (all.flatMap fun (name, value) => match name, value with
    | "[]", .list rounds => rounds.map (·.fields)
    | _, _ => []).toArray
  -- Those of the first sample go before the others (8.8.8.1).
  let first? := all.get? TrackRunBox.first_sample_flags
  let (samples, decoded, place) ← count.foldM (init := (own.track.samples, own.decoded, place)) fun i _ (samples, decoded, place) => do
    if place < origin then throw (.table "trun")
    let row := rows.getD i []
    let duration := (row.get? TrackRunBox.sample_duration).getD defaults.duration
    let size := (row.get? TrackRunBox.sample_size).getD defaults.size
    let flags := ((if i = 0 then first? else none) <|> row.get? TrackRunBox.sample_flags).getD defaults.flags
    let shown := shownAt own.track.hides decoded ((row.get? TrackRunBox.sample_composition_time_offset).getD 0)
    return (samples.push { entry := defaults.entry, offset := (place - origin).toNat, size, decoded, duration, shown, isSync := isSyncBy flags, fragment := some fragment }, decoded + duration, place + size)
  return ({ track := { own.track with samples }, decoded }, place)

/-- From where on the places of a fragment's data count (Table 6): from one that it says, which is a place of the file or of the box with a number that they are in; else from the beginning of the `MovieFragmentBox`, if its flag says so;
else from behind the data of the fragment before it, and for the first one from the beginning of that box with a number or of the `MovieFragmentBox`. [ISO/IEC 14496-12: 8.8.7.1/4, 5, 17;
8.8.7.3/1] -/
def baseOf (said? : Option Nat) (isByFragment isIdentified : Bool) (before? : Option Int) (fragment origin : Nat) : Int :=
  match said? with
  | some place => (if isIdentified then origin else 0) + place
  | none => if isByFragment then fragment else before?.getD (if isIdentified then origin else fragment)

/-- With the runs of a `TrackFragmentBox` (8.8.6.1, units 1 to 3; 8.8.7.1, unit 2; 8.8.8.1, units 1 and 2), by its header, and the place behind its data. `start` and `number` are of the `MovieFragmentBox` around it, and `before?` is the place
behind the data of the fragment before it there (8.8.7.1, units 4, 5 and 17). [ISO/IEC 14496-12: 8.8.6.1/5; 8.8.7.1/15; 8.8.8.1/2, 3, 7, 8; 8.8.8.3/2; 8.8.12.1/2, 7, 9, 10, 12; 8.8.12.3/1,
2] -/
def Growing.with_ (own : Growing) (box : Box) (header : Fields) (flags : Nat) (data : ByteArray) (defaults : Defaults) (start number : Nat) (before? : Option Int) (most : Nat) : Except NoSamples (Growing × Int) := do
  let inside := (box.inside data).all
  let defaults := defaults.with_ header
  -- The data reference of their entry says whether they are in a box with a number.
  let source := (((if defaults.entry = 0 then none else own.track.entries[defaults.entry - 1]?).bind fun entry => entry.read data SampleEntry { numbers := [("format", entry.type)] }).bind fun all =>
    let index := all.get SampleEntry.data_reference_index
    if index = 0 then none else own.track.sources[index - 1]?).getD .own
  let isIdentified := source matches .identified _ | .ofFragment
  let origin := if isIdentified then ((({ file := data, fragment := some (0, number) } : Around).region source).toOption.map (·.2.1)).getD 0 else 0
  let base := baseOf (header.get? TrackFragmentHeaderBox.base_data_offset) (flags &&& 0x20000 != 0) isIdentified before? start origin
  -- When its first sample is decoded (8.8.12.1, units 1, 2 and 10; 8.8.12.3, units 1 and 2). The one before it stays until then, also where the fragment has none (8.8.12.1, units 7 and 12), and a time in front of its end is none (unit 9).
  let own ← match known? inside data "tfdt" TrackFragmentBaseMediaDecodeTimeBox with
    | none => pure own
    | some box =>
      let some time := (box.read data TrackFragmentBaseMediaDecodeTimeBox).bind (·.get? TrackFragmentBaseMediaDecodeTimeBox.baseMediaDecodeTime) | throw (.table "tfdt")
      if time < own.decoded then throw (.table "tfdt")
      let isPause := own.track.pauses.getLast? = some own.track.samples.size
      pure { decoded := time, track := if isPause then own.track else { own.track with samples := own.track.samples.modify (own.track.samples.size - 1) fun last => { last with duration := time - last.decoded } } }
  -- Time without samples, and no runs (8.8.6.1, unit 5; 8.8.7.1, unit 15; 8.8.8.1, unit 3).
  if flags &&& 0x10000 != 0 then return ({ decoded := own.decoded + defaults.duration, track := { own.track with pauses := own.track.pauses ++ [own.track.samples.size] } }, base)
  (ofType inside "trun").foldlM (init := (own, base)) fun (own, place) box => do
    let some all := box.run? data | throw (.table "trun")
    -- A place of its own is added to that of the fragment (8.8.8.1, units 8 and 10; 8.8.8.3, unit 2). Without one a run begins behind the one before it, and the first one there (8.8.8.1, unit 7).
    own.run all defaults number ((all.get? TrackRunBox.data_offset).elim place (base + ·)) origin most

/-! ## A movie with its fragments -/

/-- What a `MovieFragmentBox` adds to the tracks (8.8.4.1, units 2, 3, 7 and 8): it has a number (8.8.5.1, units 1 and 2; 8.8.5.3, unit 1), and boxes that are each for the track with the number in their header (8.8.6.1, units 1 to 3; 8.8.7.1,
units 1 and 2). What is said for all of its samples stands in the `trex` of the track, which has to be there (8.8.3.1, unit 1; 8.8.3.3, unit 10). A track that it can't be added to has no samples, and says why.
[ISO/IEC 14496-12: 8.8.3.3/10; 8.8.4.1/2, 3, 7, 8; 8.8.5.1/2; 8.8.6.1/2, 3; 8.8.7.1/1, 2] -/
def added (data : ByteArray) (defaults : List (Nat × Defaults)) (most : Nat) (tracks : Array Growing) (fragment : Box) : Array Growing :=
  let inside := (fragment.inside data).all
  let number := ((read? inside data "mfhd" MovieFragmentHeaderBox).map fun (_, all) => all.get MovieFragmentHeaderBox.sequence_number).getD 0
  ((ofType inside "traf").foldl (init := (tracks, (none : Option Int))) fun (tracks, before?) part => (do
    let box ← first? (part.inside data).all "tfhd"
    let header ← box.header? data
    let i ← tracks.findIdx? fun (one : Growing) => one.track.id = header.get TrackFragmentHeaderBox.track_ID && one.track.noSamples.isNone
    let own ← tracks[i]?
    let out : Except NoSamples (Growing × Int) := match defaults.lookup own.track.id with
      | none => .error (.table "trex")
      | some usual => own.with_ part header (box.flags data) data usual fragment.start number before? most
    return match out with
      | .ok (own, stop) => (tracks.setIfInBounds i own, some stop)
      | .error why => (tracks.setIfInBounds i { own with track := { own.track with noSamples := some why, samples := #[] } }, before?)).getD (tracks, before?)).1

/-- The movie of a file by its outermost boxes, with all that its fragments add in their order (8.8.1.1). Each track has no more samples than so many, or none.

How long all of it takes can stand in a box of its own (8.8.2), in the place of what a track's header says of a movie without fragments (Table 5). Without that box it is worked out from the fragments, or has no end when the movie says 0 (8.8.2.1).
[ISO/IEC 14496-12: 8.8.1.1/1, 3; 8.8.2.1/2, 3, 5; 8.8.2.3/1; 8.8.4.1/1, 6] -/
def fullMovie? (data : ByteArray) (all : List Box) (most : Nat) : Option Movie := do
  let own ← movie? data all most
  let fragments := ofType all "moof"
  if fragments.isEmpty then return own
  let extends_ := (((first? all "moov").bind fun box => first? (box.inside data).all "mvex").map fun box => (box.inside data).all).getD []
  let defaults := (ofType extends_ "trex").filterMap (·.defaults? data)
  -- [brands/requirement-6]
  -- [ISO/IEC 23008-12: 10.3.1.2/2]
  let grown : Array Growing := fragments.foldl (added data defaults most) (own.tracks.map Growing.of).toArray
  let said? := (read? extends_ data "mehd" MovieExtendsHeaderBox).map fun (box, fields) => (fields.get? MovieExtendsHeaderBox.fragment_duration).bind (durationOf (box.version data))
  let isOpen := own.duration.getD 0 = 0
  let length (track : Track) : Nat := (((track.timeline own.timescale).map (·.seconds)).sum * own.timescale).ceil.toNat
  let lasting (length : Nat) : Option Nat := said?.getD (if isOpen then none else some length)
  let tracks := grown.toList.map (·.track)
  return { own with
    tracks := tracks.map fun one => if one.samples.any (·.fragment.isSome) then { one with duration := lasting (length one) } else one
    duration := lasting (tracks.foldl (fun most one => max most (length one)) 0) }

end Mp4
