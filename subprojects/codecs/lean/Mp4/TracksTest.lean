import Mp4.ItemsTest
import Mp4.Tracks

/-!
# Tests of tracks (ISO/IEC 14496-12, 8.2 to 8.7 and 12.1)

Boxes are put together here from numbers, and the first examples are those that the text has: Tables 3 and 4 with the values of 8.6.1.2.2 and 8.6.1.3.2, and the edit lists of 8.6.6.4.
-/

namespace Mp4.TracksTest

open Raster Mp4 ItemsTest

def s16 (n : Int) : ByteArray := u16 (n % 2 ^ 16).toNat
def s32 (n : Int) : ByteArray := u32 (n % 2 ^ 32).toNat
def s64 (n : Int) : ByteArray := u64 (n % 2 ^ 64).toNat
/-- A table: how many entries it has, and each of them. -/
def table {α : Type} (type : String) (version : Nat) (all : List α) (entry : α → ByteArray) (flags : Nat := 0) : ByteArray := full type version flags (join (u32 all.length :: all.map entry))

/-- Runs of durations, of offsets, chunks and sizes, as the boxes of a `SampleTableBox` have them. -/
structure Tables where
  durations : List (Nat × Nat) := [(1, 1)]
  offsets : Option (Nat × List (Nat × Int)) := none
  runs : List (Nat × Nat × Nat) := [(1, 1, 1)]
  chunks : List Nat := [0]
  sizes : ByteArray := full "stsz" 0 0 (u32 1 ++ u32 1)
  sync : Option (List Nat) := none
  /-- Other boxes behind these. -/
  more : List ByteArray := []

def Tables.boxes (own : Tables) (wide : Bool := false) : List ByteArray :=
  [table "stsd" 0 [boxBytes "none" .empty] (fun one => one), table "stts" 0 own.durations fun (n, d) => u32 n ++ u32 d] ++ (own.offsets.toList.map fun (version, all) => table "ctts" version all fun (n, d) => u32 n ++ s32 d) ++
    [table "stsc" 0 own.runs fun (first, n, entry) => join [u32 first, u32 n, u32 entry], own.sizes, if wide then table "co64" 0 own.chunks u64 else table "stco" 0 own.chunks u32] ++
    (own.sync.toList.map fun all => table "stss" 0 all u32) ++ own.more

/-- The samples of such a table, or why there are none. -/
def samples (own : Tables) (most : Nat := 1000) (wide : Bool := false) : Except NoSamples (List Sample) :=
  let data := join (own.boxes wide)
  (samplesOf (boxes data false 0 data.size).all data most).map (·.toList)

/-- Sizes that are all the same. -/
def alike (size count : Nat) : ByteArray := full "stsz" 0 0 (u32 size ++ u32 count)
def sizes (all : List Nat) : ByteArray := full "stsz" 0 0 (join (u32 0 :: u32 all.length :: all.map u32))

/-- spec 068 FR1 (8.6.1.1, Table 3; 8.6.1.2.2; 8.6.1.3.2): fourteen frames of 10 units, which are shown in another order than they are decoded in. -/
def times_are_those_of_table_3 : Bool :=
  match samples { durations := [(14, 10)], offsets := some (0, [(1, 10), (1, 30), (2, 0), (1, 30), (2, 0), (1, 10), (1, 30), (2, 0), (1, 30), (2, 0)]), sizes := alike 7 14, runs := [(1, 14, 1)] } with
  | .ok all => all.map (·.decoded) == [0, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130] && all.map (·.duration) == List.replicate 14 10 &&
    all.map (·.shown) == [10, 40, 20, 30, 70, 50, 60, 80, 110, 90, 100, 140, 120, 130].map some
  | .error _ => false

/-- spec 068 FR1 (8.6.1.1, Table 4): twelve frames that begin with one that comes third. -/
def times_are_those_of_table_4 : Bool :=
  match samples { durations := [(12, 10)], offsets := some (0, (List.replicate 4 [(1, 30), (2, 0)]).flatten), sizes := alike 7 12, runs := [(1, 12, 1)] } with
  | .ok all => all.map (·.shown) == [30, 10, 20, 60, 40, 50, 90, 70, 80, 120, 100, 110].map some
  | .error _ => false

/-- spec 068 FR1 (8.6.1.3): offsets have a sign in version 1 only, and the least one there is says that a sample is not shown (8.6.1.1). -/
def offsets_have_a_sign : Bool :=
  let shown (version : Nat) := (samples { durations := [(3, 10)], offsets := some (version, [(1, 5), (1, -10), (1, -2 ^ 31)]), sizes := alike 7 3, runs := [(1, 3, 1)] }).map fun all => all.map (·.shown)
  shown 1 == .ok [some 5, some 0, none] && shown 0 == .ok [some 5, some (10 + 2 ^ 32 - 10), some (20 + 2 ^ 31)]

/-- spec 068 FR1 (ISO/IEC 23008-12, 7.3): in a track of pictures that offset says so only beside a box whose least offset is another one. -/
def pictures_are_hidden_by_two_boxes : Bool :=
  let cslg (least : Int) (version : Nat := 0) : ByteArray := full "cslg" version 0 (join ([0, least, 0, 0, 9].map fun n => if version = 1 then u64 (n % 2 ^ 64).toNat else s32 n))
  let of (handler : String) (more : List ByteArray) := hidesBy (code handler) (boxes (join more) false 0 (join more).size).all (join more)
  of "pict" [] == false && of "pict" [cslg 0] && of "pict" [cslg (-5)] && of "pict" [cslg (-2 ^ 31)] == false && of "pict" [cslg (1 - 2 ^ 31) 1] && of "pict" [cslg (-2 ^ 40) 1] == false && of "vide" [] && of "vide" [cslg (-2 ^ 31)] &&
  shownAt true 7 (-2 ^ 31) == none && shownAt false 7 (-2 ^ 31) == some (7 - 2 ^ 31) && shownAt true 7 (1 - 2 ^ 31) == some (8 - 2 ^ 31)

/-- spec 068 FR1 (8.7.3 to 8.7.5): where samples are, by runs of chunks with their entries, in 32 bits and in 64. -/
def samples_have_places : Bool :=
  let own : Tables := { durations := [(2, 1), (5, 2)], runs := [(1, 2, 1), (3, 3, 2)], chunks := [100, 200, 50], sizes := sizes [1, 2, 3, 4, 5, 6, 7] }
  let expected := [(1, 100, 1), (1, 101, 2), (1, 200, 3), (1, 203, 4), (2, 50, 5), (2, 55, 6), (2, 61, 7)]
  let places (own : Tables) (wide : Bool := false) := (samples own (wide := wide)).map fun all => all.map fun one => (one.entry, one.offset, one.size)
  places own == .ok expected && places own true == .ok expected && ((samples own).map fun all => all.map (·.decoded)) == .ok [0, 1, 2, 4, 6, 8, 10] &&
    -- In fewer bits: two sizes in a byte, one in a byte, and one in two.
    [(4, [0x12, 0x34, 0x56, 0x70]), (8, [1, 2, 3, 4, 5, 6, 7]), (16, [0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7])].all (fun (width, all) =>
      places { own with sizes := full "stz2" 0 0 (join [bytes [0, 0, 0, width], u32 7, bytes all]) } == .ok expected) &&
    -- The last run goes to the end, and a chunk that has fewer samples than the table says is the last one with any.
    places { own with durations := [(9, 1)], chunks := [100, 200, 50, 300], sizes := alike 2 9 } == .ok [(1, 100, 2), (1, 102, 2), (1, 200, 2), (1, 202, 2), (2, 50, 2), (2, 52, 2), (2, 54, 2), (2, 300, 2), (2, 302, 2)]

/-- The tables of a movie whose samples all come in fragments. -/
def noSamplesYet : Tables := { durations := [], runs := [], chunks := [], sizes := alike 0 0 }

/-- spec 068 FR1 (4.2.2): a box whose version the text does not have is as if it were not there: the samples are those of a table without it, and the next box of the type counts. Files 316 to 318. -/
def boxes_of_unknown_versions_are_passed_over : Bool :=
  let own : Tables := { durations := [(4, 1)], runs := [(1, 2, 1)], chunks := [0, 10], sizes := alike 1 4 }
  let of (before : List ByteArray) (after : List ByteArray := []) : Except NoSamples (List Sample) := let data := join (before ++ own.boxes ++ after); (samplesOf (boxes data false 0 data.size).all data 9).map (·.toList)
  let usual := samples own
  let numbers (type : String) (version : Nat) (all : List Nat) := full type version 0 (join (all.map u32))
  usual.toOption.map List.length == some 4 && of [numbers "stss" 1 [1, 2]] == usual && of [numbers "ctts" 2 [1, 4, 5]] == usual && of [full "co64" 1 0 (join [u32 1, u64 7])] == usual && of [numbers "stz2" 1 [4, 4, 0]] == usual &&
  ["stts", "stsz", "stsc", "stco"].all (fun type => of [numbers type 1 [0, 0]] == usual) && of [numbers "stsd" 2 [0]] == usual &&
  -- The next one counts.
  (of [] [numbers "stss" 1 [1, 2], numbers "stss" 0 [1, 3], numbers "stss" 0 [1, 4]]).map (fun all => all.map (·.isSync)) == .ok [false, false, true, false] &&
  (of [] [numbers "ctts" 3 [1, 4, 5], numbers "ctts" 1 [1, 4, 6]]).map (fun all => all.map (·.shown)) == .ok [some 6, some 7, some 8, some 9] &&
  -- A table that has to be there is missing then.
  (let data := join (own.boxes.map fun box => box.extract 0 8 ++ bytes [1] ++ box.extract 9 box.size); samplesOf (boxes data false 0 data.size).all data 9 == .error (.table "stsz"))

/-- spec 068 FR1 (8.5.1.1, 8.8.1.1): a movie whose samples come in fragments has tables without entries, and a track that refers to no data has no table at all. -/
def tables_can_be_empty : Bool :=
  samples noSamplesYet == .ok [] && samples noSamplesYet 0 == .ok [] && samples noSamplesYet (wide := true) == .ok [] && samplesOf [] .empty 9 == .ok #[] && samples { noSamplesYet with runs := [(1, 5, 1)] } == .ok [] &&
  samples { noSamplesYet with chunks := [8] } == .error (.table "stsc")

/-- spec 068 FR1: tables that say too little, or something else than they can, by the name of the box; and a table with more samples than somebody wants. -/
def tables_that_are_wrong_are_named : Bool :=
  let own : Tables := { durations := [(4, 1)], runs := [(1, 2, 1)], chunks := [0, 10], sizes := alike 1 4 }
  let why (own : Tables) (most : Nat := 4) : Except NoSamples Nat := (samples own most).map List.length
  why own == .ok 4 && why own 3 == .error .tooMany && why { own with durations := [(3, 1)] } == .error (.table "stts") && why { own with offsets := some (0, [(3, 1)]) } == .error (.table "ctts") &&
  -- A track whose samples are somewhere has to have entries (8.5.1.1, unit 5).
  (let data := join (own.boxes.drop 1); samplesOf (boxes data false 0 data.size).all data 9 == .error (.table "stsd")) &&
  why { own with runs := [(2, 2, 1)] } == .error (.table "stsc") && why { own with runs := [] } == .error (.table "stsc") &&
  why { own with runs := [(1, 2, 1), (1, 3, 1)] } == .error (.table "stsc") && why { own with chunks := [0] } == .error (.table "stsc") && why { own with sizes := .empty } == .error (.table "stsz") &&
  why { own with sizes := full "stz2" 0 0 (join [bytes [0, 0, 0, 4], u32 4, bytes [0x11, 0x11]]) } == .ok 4 && why { own with sizes := full "stz2" 0 0 (join [bytes [0, 0, 0, 2], u32 4, bytes [0x55]]) } == .error (.table "stz2") &&
  -- A run that says of itself that it has billions of samples makes no more than there are.
  why { own with durations := [(2 ^ 32 - 1, 1)], offsets := some (0, [(2 ^ 32 - 1, 0)]), runs := [(1, 2 ^ 32 - 1, 1)] } == .ok 4 && why { own with sizes := alike 1 (2 ^ 32 - 1) } == .error .tooMany &&
  -- Runs behind the last chunk are for none.
  why { own with runs := [(1, 2, 1), (3, 9, 1), (2 ^ 32 - 1, 9, 1)] } == .ok 4

/-- spec 068 FR1 (8.6.2): the samples with which decoding can begin; all of them without the box, and none with an empty one. -/
def samples_that_begin_are_told : Bool :=
  let of (sync : Option (List Nat)) := (samples { durations := [(4, 1)], runs := [(1, 4, 1)], sizes := alike 1 4, sync }).map fun all => all.map (·.isSync)
  of none == .ok [true, true, true, true] && of (some [1, 3]) == .ok [true, false, true, false] && of (some []) == .ok [false, false, false, false]

/-! ## Boxes around them -/

/-- A track: its header, its edits, its references and its samples. -/
structure Made where
  id : Nat := 1
  version : Nat := 0
  flags : Nat := 3
  duration : Nat := 0
  matrix : List Int := [65536, 0, 0, 0, 65536, 0, 0, 0, 0x40000000]
  /-- How wide and how high it is, in pixels. -/
  size : Nat × Nat := (64, 48)
  edits : Option (Nat × Nat × List (Nat × Int × Int × Nat)) := none
  references : List (String × List Nat) := []
  timescale : Nat := 600
  handler : String := "vide"
  entries : List ByteArray := [boxBytes "none" (bytes [0, 0, 0, 0, 0, 0, 0, 1])]
  sources : List ByteArray := [full "url " 0 1 .empty]
  tables : Tables := {}
  /-- Another box in the place of the one with these entries. -/
  stsd : Option ByteArray := none

def Made.box (own : Made) : ByteArray :=
  let long (n : Nat) : ByteArray := if own.version = 1 then u64 n else u32 n
  let tkhd := full "tkhd" own.version own.flags (join ([long 1, long 2, u32 own.id, u32 0, long own.duration, u32 0, u32 0, s16 0, s16 7, s16 0, u16 0] ++ own.matrix.map s32 ++ [u32 (own.size.1 * 65536), u32 (own.size.2 * 65536)]))
  let edts := own.edits.toList.map fun (version, flags, all) => boxBytes "edts" (table "elst" version all (fun (duration, time, rate, part) =>
    join [if version = 1 then u64 duration else u32 duration, if version = 1 then s64 time else s32 time, s16 rate, u16 part]) flags)
  let tref := if own.references.isEmpty then [] else [boxBytes "tref" (join (own.references.map fun (type, all) => boxBytes type (join (all.map u32))))]
  let stbl := boxBytes "stbl" (join (own.stsd.getD (table "stsd" 0 own.entries (fun one => one)) :: own.tables.boxes.drop 1))
  let minf := boxBytes "minf" (join [boxBytes "dinf" (table "dref" 0 own.sources fun one => one), stbl])
  boxBytes "trak" (join ([tkhd] ++ edts ++ tref ++ [boxBytes "mdia" (join [
    full "mdhd" own.version 0 (join [long 1, long 2, u32 own.timescale, long 0, u16 0x55c4, u16 0]), full "hdlr" 0 0 (join [u32 0, u32 (code own.handler), u32 0, u32 0, u32 0, u8 0]), minf])]))

def movieOf (tracks : List Made) (timescale : Nat := 600) (duration : Nat := 0) (most : Nat := 1000) : Option Movie :=
  let mvhd := full "mvhd" 0 0 (join ([u32 1, u32 2, u32 timescale, u32 duration, u32 65536, u16 256, u16 0, u32 0, u32 0] ++ [65536, 0, 0, 0, 65536, 0, 0, 0, 0x40000000].map s32 ++ List.replicate 6 (u32 0) ++ [u32 9]))
  let data := boxBytes "ftyp" (u32 (code "isom") ++ u32 0) ++ boxBytes "moov" (join (mvhd :: tracks.map (·.box)))
  movie? data (fileBoxes data).all most
def trackOf (own : Made) (most : Nat := 1000) : Track := (((movieOf [own] (most := most)).bind (·.tracks.head?)).getD { id := 0, timescale := 0, handler := 0 })

/-- spec 068 FR1 (8.2.2, 8.3.2, 8.3.3, 8.4.2, 8.4.3): what the headers of a movie and of a track say, in both versions. A duration of nothing but ones is one that nobody knows. -/
def headers_are_read : Bool :=
  let own : Made := { id := 5, flags := 1, duration := 1200, references := [("auxl", [1, 2]), ("prem", [3])], timescale := 90000, handler := "auxv" }
  [0, 1].all (fun version =>
    let t := trackOf { own with version }
    t.id == 5 && t.isEnabled && !t.isInMovie && !t.isShape && t.duration == some 1200 && t.matrix == some {} && t.width == 64 * 65536 && t.height == 48 * 65536 &&
      t.timescale == 90000 && t.handler == code "auxv" && t.refersTo "auxl" == [1, 2] && t.refersTo "prem" == [3] && t.refersTo "thmb" == [] && t.sources == [.own] && t.edits.isNone && t.noSamples.isNone && t.samples.size == 1) &&
  (trackOf { own with duration := 2 ^ 32 - 1 }).duration == none && (trackOf { own with version := 1, duration := 2 ^ 64 - 1 }).duration == none && (trackOf { own with version := 1, duration := 2 ^ 32 - 1 }).duration == some (2 ^ 32 - 1) &&
  !(trackOf { own with flags := 2 }).isEnabled && (trackOf { own with flags := 2 }).isInMovie && (trackOf { own with flags := 8 }).isShape &&
  (movieOf [own, { own with id := 6 }] 1000 77).any (fun m => m.timescale == 1000 && m.duration == some 77 && m.tracks.map (·.id) == [5, 6]) && (movieOf [] 1000 (2 ^ 32 - 1)).any (·.duration.isNone) &&
  -- As many entries as the table says, though there are more boxes behind them (8.5.2.3).
  (let entry := boxBytes "none" (bytes [0, 0, 0, 0, 0, 0, 0, 1]); let count (n : Nat) := (trackOf { own with stsd := some (full "stsd" 0 0 (join [u32 n, entry, entry, entry])) }).entries.length; [0, 1, 2, 3, 4].map count == [0, 1, 2, 3, 3]) &&
  -- A track whose samples cannot be found is there, and says why.
  (trackOf { own with tables := { chunks := [] } }).noSamples == some (.table "stsc") && (trackOf own 0).noSamples == some .tooMany && (trackOf { own with id := 9 } 0).id == 9 &&
  (movie? (boxBytes "moov" .empty) (fileBoxes (boxBytes "moov" .empty)).all 9).isNone && (movie? .empty [] 9).isNone

/-- spec 068 FR1 (7.3.2): a matrix as its numbers stand in a header, the text's own that makes an image twice as large, one that moves, and one after the other. -/
def matrices_move_places : Bool :=
  let one : Int := 65536
  let twice := Matrix.of? [2 * one, 0, 0, 0, 2 * one, 0, 0, 0, 2 ^ 30]
  let moved := Matrix.of? [one, 0, 0, 0, one, 0, 20 * one, 30 * one, 2 ^ 30]
  let turned := Matrix.of? [0, one, 0, -one, 0, 0, 48 * one, 0, 2 ^ 30]
  (twice.map (·.at_ 3 4)) == some (6, 8) && (moved.map (·.at_ 3 4)) == some (23, 34) && (turned.map (·.at_ 3 4)) == some (44, 3) &&
  (do return ((← turned).then_ (← moved)).at_ 3 4) == some ((64, 33) : Rat × Rat) && (do return ((← moved).then_ (← turned)).at_ 3 4) == some ((14, 23) : Rat × Rat) &&
  (Matrix.of? [one, 0, 1, 0, one, 0, 0, 0, 2 ^ 30]).isNone && (Matrix.of? [one, 0, 0, 0, one, 0, 0, 0, one]).isNone && (Matrix.of? []).isNone &&
  (trackOf { matrix := [2 * one, 0, 0, 0, 2 * one, 0, 0, 0, 2 ^ 30] }).matrix == twice && (movieOf []).any (·.matrix == some {})

/-- spec 068 FR1 (8.5.2.3, 8.7.2, 8.7.5): the bytes of a sample, in the file, in another one and in the payload of a box with a number, by the reference that its entry names. The number itself is the first four bytes of that payload (4.2.2). -/
def samples_have_bytes : Bool :=
  let file := join [boxBytes "imda" (u32 7 ++ bytes [30, 31, 32, 33]), bytes [40, 41, 42, 43]]
  let of (sources : List ByteArray) (index offset size : Nat) (around : Around := { file }) : Except NoData (List UInt8) :=
    let entry := boxBytes "none" (bytes [0, 0, 0, 0, 0, 0] ++ u16 index)
    let data := join [file, entry, boxBytes "dinf" (table "dref" 0 sources fun one => one)]
    let all := (boxes data false file.size data.size).all
    let t : Track := { id := 1, timescale := 1, handler := 0, entries := all.take 1, sources := ((all[1]?).map (·.sources data)).getD [] }
    (t.bytes data { around with file := data } { entry := 1, offset, size, decoded := 0, duration := 1, shown := some 0, isSync := true }).map (·.toList)
  let here := full "url " 0 1 .empty
  of [here] 1 16 3 == .ok [40, 41, 42] && of [here] 0 16 3 == .error .reference && of [here] 2 16 3 == .error .reference && of [here] 1 (2 ^ 32) 1 == .error .range &&
  of [here, full "imdt" 0 0 (u32 7)] 2 5 2 == .ok [31, 32] && of [here, full "imdt" 0 0 (u32 7)] 2 7 2 == .error .range && of [full "imdt" 0 0 (u32 8)] 1 0 1 == .error .noBox &&
  of [full "url " 0 0 ("a.mp4".toUTF8.push 0)] 1 1 2 == .error .elsewhere &&
  of [full "url " 0 0 ("a.mp4".toUTF8.push 0)] 1 1 2 { file, other := fun _ location => if location == "a.mp4".toUTF8 then some (bytes [1, 2, 3]) else none } == .ok [2, 3]

/-! ## What is shown when -/

/-- A track of three samples of 3, 3 and 4 units, of which 10 are a second, in a movie with 10 units in a second. -/
def three (edits : Option (Nat × List (Nat × Int × Int × Nat))) (duration : Nat := 10) (offsets : Option (Nat × List (Nat × Int)) := none) (version : Nat := 0) : Track :=
  trackOf { edits := edits.map fun (flags, all) => (version, flags, all), duration, timescale := 10, tables := { durations := [(2, 3), (1, 4)], offsets, runs := [(1, 3, 1)], sizes := alike 1 3 } }
def shown (own : Track) (scale : Nat := 10) : List (Option Nat × Rat) := (own.timeline scale).map fun one => (one.sample, one.seconds)

/-- spec 068 FR1 (8.6.6.4): the text's own edit lists, with its numbers: ten seconds of nothing in front of thirty; a movie that begins with the frame at 20, and goes on to its end by a duration of 0; and two seconds of
nothing in front of what there is, which is nothing in the movie that comes in front of its fragments (8.6.6.1). Files 312 to 314. -/
def edits_are_those_of_the_text : Bool :=
  -- A track with one sample a second, in a movie with 600 units in a second.
  let own (edits : List (Nat × Int × Int × Nat)) (offset : Int := 0) := trackOf { edits := some (0, 0, edits), timescale := 1, tables := { durations := [(40, 1)], offsets := some (1, [(40, offset)]), runs := [(1, 40, 1)], sizes := alike 1 40 } }
  shown (own [(6000, -1, 1, 0), (18000, 0, 1, 0)]) 600 == (none, 10) :: (List.range 30).map (fun i => (some i, 1)) &&
  shown (own [(0, 20, 1, 0)] 20) 600 == (List.range 40).map (fun i => (some i, 1)) && shown (own [(1200, -1, 1, 0), (0, 0, 1, 0)]) 600 == (none, 2) :: (List.range 40).map (fun i => (some i, 1)) &&
  shown (trackOf { edits := some (0, 0, [(1200, -1, 1, 0), (0, 0, 1, 0)]), timescale := 1, tables := noSamplesYet }) 600 == [(none, 2)]

/-- spec 068 FR1 (8.3.2.1, 8.6.1.4.1, 8.6.6): what is shown without edits, and with parts, speeds, points that stay, and the way back (ISO/IEC 23000-22, 8.6). Files 237 to 241. -/
def edits_say_what_is_shown : Bool :=
  let all : List (Option Nat × Rat) := [(some 0, 3/10), (some 1, 3/10), (some 2, 4/10)]
  shown (three none) == all && shown (three (some (0, [(10, 0, 1, 0)]))) == all && shown (three (some (0, [(10, 0, 1, 0)])) (version := 1)) == all && shown (three (some (0, []))) == [] &&
  -- From the middle of a sample to the middle of another one.
  shown (three (some (0, [(4, 1, 1, 0)]))) == [(some 0, 2/10), (some 1, 2/10)] &&
  -- Half as fast, and three times and a half as fast.
  shown (three (some (0, [(20, 0, 0, 0x8000)]))) == all.map (fun (n, s) => (n, 2 * s)) && shown (three (some (0, [(2, 0, 3, 0x8000)]))) == [(some 0, 6/70), (some 1, 6/70), (some 2, 2/70)] &&
  -- One point stays; one behind the end shows nothing.
  shown (three (some (0, [(7, 4, 0, 0)]))) == [(some 1, 7/10)] && shown (three (some (0, [(7, 10, 0, 0)]))) == [(none, 7/10)] &&
  -- A duration of 0 is that of all samples, from the middle of one of them on, at half the speed and as a point that stays. In front of another edit it is a part without length, and so is a pause of 0.
  shown (three (some (0, [(0, 0, 1, 0)]))) == all && shown (three (some (0, [(0, 4, 1, 0)]))) == [(some 1, 2/10), (some 2, 4/10), (none, 4/10)] && shown (three (some (0, [(0, 0, 0, 0x8000)]))) == [(some 0, 6/10), (some 1, 4/10)] &&
  shown (three (some (0, [(0, 4, 0, 0)]))) == [(some 1, 1)] && shown (three (some (0, [(0, 4, 1, 0), (3, 0, 1, 0)]))) == [(some 0, 3/10)] && shown (three (some (0, [(3, 0, 1, 0), (0, -1, 1, 0)]))) == [(some 0, 3/10), (none, 0)] &&
  -- Backwards, at the normal speed and at half of it: -1 + 1/2.
  shown (three (some (0, [(10, 0, -1, 0)]))) == all.reverse && shown (three (some (0, [(20, 0, -1, 0x8000)]))) == (all.map fun (n, s) => (n, 2 * s)).reverse &&
  -- Behind the last sample there is nothing, and in front of the first one, too.
  shown (three (some (0, [(12, 0, 1, 0)]))) == all ++ [(none, 2/10)] && shown (three none (offsets := some (0, [(3, 5)]))) == (none, 5/10) :: all &&
  -- In the order in which they are shown, and without the one that is not.
  shown (three none (offsets := some (0, [(1, 7), (1, 0), (1, 0)]))) == [(none, 3/10), (some 1, 3/10), (some 2, 1/10), (some 0, 3/10)] && shown (three none (offsets := some (1, [(1, 0), (1, -2 ^ 31), (1, 0)]))) == [(some 0, 6/10), (some 2, 4/10)]

/-- spec 068 FR1 (8.6.6.1): edits are repeated until the track is over, which can be in the middle of them, or without end. -/
def edits_are_repeated : Bool :=
  let of (flags duration : Nat) (edit : Nat := 10) := (three (some (flags, [(edit, 0, 1, 0)])) duration).plays 10
  of 1 10 == some 1 && of 1 25 == some (5/2) && of 1 (2 ^ 32 - 1) == none && of 0 25 == some 1 && (three none 25).plays 10 == some 1 && (three (some (1, [])) 25).plays 10 == some 1 &&
  -- An edit of all that there is takes as long as that.
  of 1 20 0 == some 2

/-- spec 068 FR1 (ISO/IEC 23008-12, 3.1.49): the sample that is parallel to one of another track is the last one that is decoded at its time or before. -/
def parallel_samples_are_found : Bool :=
  let own := three none
  [((0 : Rat), some 0), (29/100, some 0), (3/10, some 1), (59/100, some 1), (6/10, some 2), (99, some 2), (-1, none)].all fun (time, expected) => own.parallel? time == expected

end Mp4.TracksTest

open Mp4.TracksTest

#guard times_are_those_of_table_3
#guard times_are_those_of_table_4
#guard offsets_have_a_sign
#guard pictures_are_hidden_by_two_boxes
#guard samples_have_places
#guard boxes_of_unknown_versions_are_passed_over
#guard tables_can_be_empty
#guard tables_that_are_wrong_are_named
#guard samples_that_begin_are_told
#guard headers_are_read
#guard matrices_move_places
#guard samples_have_bytes
#guard edits_are_those_of_the_text
#guard edits_say_what_is_shown
#guard edits_are_repeated
#guard parallel_samples_are_found
