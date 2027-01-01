import Mp4.Tracks

/-!
# Movie fragments (ISO/IEC 14496-12, 8.8)

A movie can go on behind its `MovieBox`: each `MovieFragmentBox` adds samples to some of its tracks, as a file has them that is written while it is made, or sent in parts. `fullMovie?` gives the movie with all of them, so
that nobody behind it has to know whether a sample came with a fragment.
-/

namespace Mp4

open Raster Raster.Sdl Gen.Iso14496_12

/-! ## Boxes whose flags say which fields they have -/

/-- A class without the fields that a box does not have. That flags say it stands only in the comments of the class (8.8.7.2, 8.8.8.2). -/
def having (isThere : String → Bool) : (fuel : Nat) → List Member → List Member
  | 0, _ => []
  | fuel + 1, all => all.filterMap fun
    | .field one => if isThere one.name then some (.field one) else none
    | .if_ condition then_ else_ =>
      let (then_, else_) := (having isThere fuel then_, having isThere fuel else_)
      if then_.isEmpty && else_.isEmpty then none else some (.if_ condition then_ else_)
    -- Rows with nothing in them take no bytes, however many there are.
    | .repeat_ body count => let body := having isThere fuel body; if body.isEmpty then none else some (.repeat_ body count)
    | other => some other

/-- The bits of `tf_flags` (8.8.7.1). -/
def headerFields : List (String × Nat) :=
  [("base_data_offset", 0x1), ("sample_description_index", 0x2), ("default_sample_duration", 0x8), ("default_sample_size", 0x10), ("default_sample_flags", 0x20)]

/-- The bits of `tr_flags` (8.8.8.1). -/
def runFields : List (String × Nat) :=
  [("data_offset", 0x1), ("first_sample_flags", 0x4), ("sample_duration", 0x100), ("sample_size", 0x200), ("sample_flags", 0x400), ("sample_composition_time_offset", 0x800)]

/-- What such a box says. -/
def Box.readBy (own : Box) (data : ByteArray) (class_ : Class) (fields : List (String × Nat)) : Option Fields :=
  let flags := own.flags data
  own.read data { class_ with body := having (fun name => (fields.lookup name).all fun mask => flags &&& mask != 0) 4 class_.body }

/-! ## What holds for samples that say nothing else -/

/-- It stands in the `TrackExtendsBox` of the track (8.8.3), and goes on in the header of each of its fragments. -/
structure Defaults where
  entry : Nat
  duration : Nat
  size : Nat
  flags : Nat
deriving Repr, DecidableEq, Inhabited

/-- `trex`, with the number of its track (8.8.3.2). -/
def Box.defaults? (own : Box) (data : ByteArray) : Option (Nat × Defaults) := (own.read data TrackExtendsBox).map fun all =>
  (all.get TrackExtendsBox.track_ID, {
    entry := all.get TrackExtendsBox.default_sample_description_index, duration := all.get TrackExtendsBox.default_sample_duration
    size := all.get TrackExtendsBox.default_sample_size, flags := all.get TrackExtendsBox.default_sample_flags })

/-- Those of a fragment (8.8.7.1). -/
def Defaults.with_ (own : Defaults) (header : Fields) : Defaults where
  entry := (header.get? TrackFragmentHeaderBox.sample_description_index).getD own.entry
  duration := (header.get? TrackFragmentHeaderBox.default_sample_duration).getD own.duration
  size := (header.get? TrackFragmentHeaderBox.default_sample_size).getD own.size
  flags := (header.get? TrackFragmentHeaderBox.default_sample_flags).getD own.flags

/-- Whether decoding can begin with a sample of these flags: `sample_is_non_sync_sample` is 0 (8.8.3.1). -/
def isSyncBy (flags : Nat) : Bool := !flags.testBit 16

/-! ## A track that grows -/

structure Growing where
  track : Track
  /-- When the next sample is decoded: behind all before it. -/
  decoded : Nat
deriving Inhabited

/-- A track as its `SampleTableBox` leaves it. -/
def Growing.of (track : Track) : Growing := { track, decoded := track.samples.foldl (fun sum one => sum + one.duration) 0 }

/-- With the samples of a `TrackRunBox` (8.8.8), whose data stand from a place of the file on, and the place behind them. The places of data that are in a box with a number are counted from there, which is `origin`. -/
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
else from behind the data of the fragment before it, and for the first one from the beginning of that box with a number or of the `MovieFragmentBox`. -/
def baseOf (said? : Option Nat) (isByFragment isIdentified : Bool) (before? : Option Int) (fragment origin : Nat) : Int :=
  match said? with
  | some place => (if isIdentified then origin else 0) + place
  | none => if isByFragment then fragment else before?.getD (if isIdentified then origin else fragment)

/-- With a `TrackFragmentBox` (8.8.6 to 8.8.8, 8.8.12), by its header, and the place behind its data. `start` and `number` are of the `MovieFragmentBox` around it, and `before?` is the place behind the data of the fragment before it there. -/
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
  -- When its first sample is decoded. The one before it stays until then, and a time in front of its end is none (8.8.12.1).
  let own ← match known? inside data "tfdt" TrackFragmentBaseMediaDecodeTimeBox with
    | none => pure own
    | some box =>
      let some time := (box.read data TrackFragmentBaseMediaDecodeTimeBox).bind (·.get? TrackFragmentBaseMediaDecodeTimeBox.baseMediaDecodeTime) | throw (.table "tfdt")
      if time < own.decoded then throw (.table "tfdt")
      let isPause := own.track.pauses.getLast? = some own.track.samples.size
      pure { decoded := time, track := if isPause then own.track else { own.track with samples := own.track.samples.modify (own.track.samples.size - 1) fun last => { last with duration := time - last.decoded } } }
  -- Time without samples, and no runs (8.8.7.1, 8.8.8.1).
  if flags &&& 0x10000 != 0 then return ({ decoded := own.decoded + defaults.duration, track := { own.track with pauses := own.track.pauses ++ [own.track.samples.size] } }, base)
  (ofType inside "trun").foldlM (init := (own, base)) fun (own, place) box => do
    let some all := box.readBy data TrackRunBox runFields | throw (.table "trun")
    -- Without a place of its own a run begins behind the one before it (8.8.8.1).
    own.run all defaults number ((all.get? TrackRunBox.data_offset).elim place (base + ·)) origin most

/-! ## A movie with its fragments -/

/-- What a `MovieFragmentBox` adds to the tracks (8.8.4). One of them that it can't be added to has no samples, and says why. -/
def added (data : ByteArray) (defaults : List (Nat × Defaults)) (most : Nat) (tracks : Array Growing) (fragment : Box) : Array Growing :=
  let inside := (fragment.inside data).all
  let number := ((read? inside data "mfhd" MovieFragmentHeaderBox).map fun (_, all) => all.get MovieFragmentHeaderBox.sequence_number).getD 0
  ((ofType inside "traf").foldl (init := (tracks, (none : Option Int))) fun (tracks, before?) part => (do
    let box ← first? (part.inside data).all "tfhd"
    let header ← box.readBy data TrackFragmentHeaderBox headerFields
    let i ← tracks.findIdx? fun (one : Growing) => one.track.id = header.get TrackFragmentHeaderBox.track_ID && one.track.noSamples.isNone
    let own ← tracks[i]?
    let out : Except NoSamples (Growing × Int) := match defaults.lookup own.track.id with
      | none => .error (.table "trex")
      | some usual => own.with_ part header (box.flags data) data usual fragment.start number before? most
    return match out with
      | .ok (own, stop) => (tracks.setIfInBounds i own, some stop)
      | .error why => (tracks.setIfInBounds i { own with track := { own.track with noSamples := some why, samples := #[] } }, before?)).getD (tracks, before?)).1

/-- The movie of a file by its outermost boxes, with all that its fragments add in their order (8.8.1.1). Each track has no more samples than so many, or none.

How long all of it takes can stand in a box of its own (8.8.2), in the place of what a track's header says of a movie without fragments (Table 5). Without that box it is worked out from the fragments, or has no end when the movie says 0 (8.8.2.1). -/
def fullMovie? (data : ByteArray) (all : List Box) (most : Nat) : Option Movie := do
  let own ← movie? data all most
  let fragments := ofType all "moof"
  if fragments.isEmpty then return own
  let extends_ := (((first? all "moov").bind fun box => first? (box.inside data).all "mvex").map fun box => (box.inside data).all).getD []
  let defaults := (ofType extends_ "trex").filterMap (·.defaults? data)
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
