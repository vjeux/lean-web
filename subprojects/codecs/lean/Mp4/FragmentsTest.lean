import Mp4.Fragments
import Mp4.TracksTest

/-!
# Tests of movie fragments (ISO/IEC 14496-12, 8.8)

Files are put together here from numbers, as in `Mp4.TracksTest`.
-/

namespace Mp4.FragmentsTest

open Raster Mp4 ItemsTest TracksTest

def trex (id : Nat) (entry : Nat := 1) (duration : Nat := 3) (size : Nat := 5) (flags : Nat := 0x10000) : ByteArray := full "trex" 0 0 (join ([id, entry, duration, size, flags].map u32))
def mehd (version duration : Nat) : ByteArray := full "mehd" version 0 (if version = 1 then u64 duration else u32 duration)
def tfhd (id : Nat := 1) (flags : Nat := 0x20000) (fields : List ByteArray := []) : ByteArray := full "tfhd" 0 flags (join (u32 id :: fields))
def tfdt (version time : Nat) : ByteArray := full "tfdt" version 0 (if version = 1 then u64 time else u32 time)
def trun (count : Nat) (flags : Nat := 0) (fields : List ByteArray := []) (version : Nat := 0) : ByteArray := full "trun" version flags (join (u32 count :: fields))
def traf (boxes : List ByteArray) : ByteArray := boxBytes "traf" (join boxes)
def moof (number : Nat) (parts : List ByteArray) : ByteArray := boxBytes "moof" (join (full "mfhd" 0 0 (u32 number) :: parts))

/-- A track whose samples all come in fragments, and one that has a sample of 4 units and 7 bytes before them. -/
def later (id : Nat := 1) : Made := { id, timescale := 10, tables := noSamplesYet }
def begun (id : Nat := 1) : Made := { id, timescale := 10, tables := { durations := [(1, 4)], chunks := [1000], sizes := alike 7 1 } }

/-- A file with some tracks, what its `MovieExtendsBox` has, and its other boxes, in a movie with 10 units in a second; and where the first of these begins. -/
def fileOf (tracks : List Made) (extends_ : List ByteArray) (behind : List ByteArray) (duration : Nat := 50) : ByteArray × Nat :=
  let mvhd := full "mvhd" 0 0 (join ([u32 1, u32 2, u32 10, u32 duration, u32 65536, u16 256, u16 0, u32 0, u32 0] ++ [65536, 0, 0, 0, 65536, 0, 0, 0, 0x40000000].map s32 ++ List.replicate 6 (u32 0) ++ [u32 9]))
  let head := boxBytes "ftyp" (u32 (code "iso6") ++ u32 0) ++ boxBytes "moov" (join (mvhd :: tracks.map (·.box) ++ [boxBytes "mvex" (join extends_)]))
  (head ++ join behind, head.size)
def movieOf (tracks : List Made) (extends_ : List ByteArray) (behind : List ByteArray) (duration : Nat := 50) (most : Nat := 100) : Option Movie :=
  let (data, _) := fileOf tracks extends_ behind duration
  fullMovie? data (fileBoxes data).all most
def trackOf (own : Made) (extends_ : List ByteArray) (behind : List ByteArray) (most : Nat := 100) : Track := (((movieOf [own] extends_ behind (most := most)).bind (·.tracks.head?)).getD { id := 0, timescale := 0, handler := 0 })

/-- Where the samples of the first track are, from the beginning of the first fragment on, with their sizes. -/
def places (own : Made) (extends_ : List ByteArray) (behind : List ByteArray) : List (Int × Nat) :=
  let (_, start) := fileOf [own] extends_ behind
  (trackOf own extends_ behind).samples.toList.map fun one => ((one.offset : Int) - start, one.size)
/-- When they are decoded, for how long they stay, when they are shown, and whether decoding can begin with them. -/
def times (own : Track) : List (Nat × Nat × Option Int × Bool) := own.samples.toList.map fun one => (one.decoded, one.duration, one.shown, one.isSync)

/-- spec 068 FR1 (8.8.1.1, 8.8.3, 8.8.7, 8.8.8): samples of fragments come behind those of the movie. What one doesn't say itself the header of its fragment says, and else the box of its track; the flags of a first sample stand alone. -/
def fragments_add_samples : Bool :=
  let first := trackOf (begun) [trex 1] [moof 1 [traf [tfhd, trun 2 0x5 [s32 100, u32 0]]]]
  times first == [(0, 4, some 0, true), (4, 3, some 4, true), (7, 3, some 7, false)] && first.noSamples.isNone && first.samples.toList.map (·.fragment) == [none, some 1, some 1] &&
  (places (begun) [trex 1] [moof 1 [traf [tfhd, trun 2 0x5 [s32 100, u32 0]]]]).drop 1 == [(100, 5), (105, 5)] &&
  -- Each sample with a duration, a size, flags and an offset of its own, which has a sign in version 1 only.
  times (trackOf (later) [trex 1] [moof 1 [traf [tfhd, trun 2 0xF01 [s32 0, u32 2, u32 9, u32 0, s32 6, u32 4, u32 8, u32 0x10000, s32 (-2)] 1]]]) == [(0, 2, some 6, true), (2, 4, some 0, false)] &&
  times (trackOf (later) [trex 1] [moof 1 [traf [tfhd, trun 1 0x800 [s32 (-2)]]]]) == [(0, 3, some (2 ^ 32 - 2), false)] &&
  places (later) [trex 1] [moof 1 [traf [tfhd, trun 2 0x201 [s32 50, u32 9, u32 8]]]] == [(50, 9), (59, 8)] &&
  -- The header of a fragment: the entry, a duration, a size and flags.
  (let t := trackOf { later with entries := [boxBytes "none" (bytes [0, 0, 0, 0, 0, 0, 0, 1]), boxBytes "none" (bytes [0, 0, 0, 0, 0, 0, 0, 1])] } [trex 1] [moof 1 [traf [tfhd 1 0x2003A [u32 2, u32 7, u32 6, u32 0], trun 1]], moof 2 [traf [tfhd, trun 1]]]
  times t == [(0, 7, some 0, true), (7, 3, some 7, false)] && t.samples.toList.map (fun one => (one.entry, one.size, one.fragment)) == [(2, 6, some 1), (1, 5, some 2)])

/-- spec 068 FR1 (8.8.8.1, units 5 and 6): a run has as many fields as its flags have bits in the lower byte, and each of its rows as many as they have in the second one, in the order of these bits. So one that nobody here knows is a number
of 32 bits, and what stands behind it is read from the right place. Those above say nothing of fields, and in the header of a fragment none does that is not known (4.2.2, unit 34). -/
def flags_say_how_many_fields_there_are : Bool :=
  let of (flags : Nat) (fields : List ByteArray) := trackOf (later) [trex 1] [moof 1 [traf [tfhd, trun 2 flags fields]]]
  let own := of 0x305 [s32 0, u32 0, u32 2, u32 9, u32 4, u32 8]
  own.samples.toList.map (fun one => (one.duration, one.size, one.isSync)) == [(2, 9, true), (4, 8, false)] &&
  -- One more in front of the first flags, one behind them, and one in each row behind the others.
  (of 0x307 [s32 0, u32 77, u32 0, u32 2, u32 9, u32 4, u32 8]).samples == own.samples && (of 0x30D [s32 0, u32 0, u32 77, u32 2, u32 9, u32 4, u32 8]).samples == own.samples &&
  (of 0x8305 [s32 0, u32 0, u32 2, u32 9, u32 77, u32 4, u32 8, u32 78]).samples == own.samples && (of 0x8F0 (List.replicate 4 (u32 77) ++ [s32 5, s32 6])).samples.toList.map (·.shown) == [some 5, some 9] &&
  -- Too few bytes for them, and a bit that is for no field.
  (of 0x8305 [s32 0, u32 0, u32 2, u32 9, u32 4, u32 8]).noSamples == some (.table "trun") && (of 0x10305 [s32 0, u32 0, u32 2, u32 9, u32 4, u32 8]).samples == own.samples &&
  (trackOf (later) [trex 1] [moof 1 [traf [tfhd 1 0x20044, trun 2]]]).samples == (trackOf (later) [trex 1] [moof 1 [traf [tfhd, trun 2]]]).samples

/-- spec 068 FR1 (8.8.7.1 with Table 6, 8.8.8.1): from where on the places of a fragment count, and a run without a place begins behind the one before it. -/
def data_have_an_origin : Bool :=
  let at_ (flags : Nat) (fields : List ByteArray) := places (later) [trex 1] [moof 1 [traf [tfhd 1 flags fields, trun 1 0x1 [s32 20], trun 2]]]
  -- At the beginning of the fragment, whether its flag says so or nothing does; and a place of the file.
  at_ 0x20000 [] == [(20, 5), (25, 5), (30, 5)] && at_ 0 [] == at_ 0x20000 [] && at_ 0x1 [u64 2000] == (let (_, start) := fileOf [later] [trex 1] []; [(2020, 5), (2025, 5), (2030, 5)].map fun (n, size) => (n - (start : Int), size)) &&
  -- The second one of two begins behind the data of the first one, also where that is of another track; with the flag each begins with the fragment.
  (let of (flags : Nat) := (movieOf [later 1, later 2] [trex 1, trex 2 (size := 7)] [moof 1 [traf [tfhd 2 flags, trun 2 0x1 [s32 40]], traf [tfhd 1 flags, trun 1], traf [tfhd 2 flags, trun 1]]]).map fun m => m.tracks.map fun one => one.samples.toList.map fun one => one.offset
  let start := (fileOf [later 1, later 2] [trex 1, trex 2 (size := 7)] []).2
  of 0 == some [[start + 54], [start + 40, start + 47, start + 59]] && of 0x20000 == some [[start], [start + 40, start + 47, start]]) &&
  -- All rows of the table: what it says, whether its flag is there, whether its data are in a box with a number, and what comes before it.
  [baseOf none true false (some 9) 100 500, baseOf none true true none 100 500, baseOf none false true (some 9) 100 500, baseOf none false true none 100 500, baseOf none false false none 100 500,
    baseOf (some 7) true true (some 9) 100 500, baseOf (some 7) false false (some 9) 100 500] == [100, 100, 9, 500, 100, 507, 7]

/-- spec 068 FR1 (8.7.2, 8.8.7.1): data in a box whose number is that of the fragment. -/
def data_go_with_the_number_of_their_fragment : Bool :=
  let own : Made := { later with sources := [full "snim" 0 0 .empty] }
  let imda (number : Nat) (data : List UInt8) := boxBytes "imda" (u32 number ++ bytes data)
  let (data, _) := fileOf [own] [trex 1 (size := 2)] [moof 1 [traf [tfhd 1 0, trun 2 0x1 [s32 4]]], imda 1 [1, 2, 3, 4, 5], moof 2 [traf [tfhd 1 0, trun 1 0x1 [s32 5]]], imda 2 [6, 7, 8]]
  match (fullMovie? data (fileBoxes data).all 9).bind (·.tracks.head?) with
  | some t => t.samples.toList.map (fun one => (one.offset, (t.bytes data { file := data } one).toOption.map (·.toList))) == [(4, some [1, 2]), (6, some [3, 4]), (5, some [7, 8])]
  | none => false

/-- spec 068 FR1 (8.8.12): the time of a fragment's first sample; the one before it stays until then, also where the fragment has no samples. One that is too early is against the text. -/
def fragments_have_times : Bool :=
  let of (boxes : List (List ByteArray)) := trackOf (begun) [trex 1] (boxes.zipIdx.map fun (own, i) => moof (i + 1) [traf (tfhd :: own)])
  times (of [[tfdt 0 9, trun 1]]) == [(0, 9, some 0, true), (9, 3, some 9, false)] && times (of [[tfdt 1 4, trun 1], [tfdt 1 (2 ^ 33)]]) == [(0, 4, some 0, true), (4, 2 ^ 33 - 4, some 4, false)] &&
  (of [[tfdt 0 3, trun 1]]).noSamples == some (.table "tfdt") && (of [[tfdt 0 3, trun 1]]).samples.isEmpty &&
  times (trackOf (later) [trex 1] [moof 1 [traf [tfhd, tfdt 0 20, trun 1]]]) == [(20, 3, some 20, false)]

/-- spec 068 FR1 (8.8.7.1): time without samples, and what is shown before, in and behind it. -/
def fragments_have_pauses : Bool :=
  let pause (duration : Nat) := moof 1 [traf [tfhd 1 0x10008 [u32 duration]]]
  let shown (behind : List ByteArray) := ((trackOf (begun) [trex 1] behind).timeline 10).map fun one => (one.sample, one.seconds)
  shown [pause 5, moof 2 [traf [tfhd, trun 1]]] == [(some 0, 4/10), (none, 5/10), (some 1, 3/10)] && shown [pause 5, moof 2 [traf [tfhd, tfdt 0 11, trun 1]]] == [(some 0, 4/10), (none, 7/10), (some 1, 3/10)] &&
  shown [moof 2 [traf [tfhd, tfdt 0 11, trun 1]]] == [(some 0, 11/10), (some 1, 3/10)] && shown [pause 5] == [(some 0, 4/10)]

/-- spec 068 FR1 (8.8.2, Table 5): how long a movie is with its fragments: by its own box, or by what they have, or without end when the movie says that it has no duration. -/
def movies_have_a_duration : Bool :=
  let of (extends_ : List ByteArray) (duration : Nat := 50) := (movieOf [{ begun with duration := 4 }] extends_ [moof 1 [traf [tfhd, trun 2]]] duration).map fun m => (m.duration, m.tracks.map (·.duration))
  of [trex 1, mehd 0 77] == some (some 77, [some 77]) && of [mehd 1 (2 ^ 40), trex 1] == some (some (2 ^ 40), [some (2 ^ 40)]) && of [trex 1] == some (some 10, [some 10]) && of [trex 1] 0 == some (none, [none]) &&
  of [trex 1, mehd 0 (2 ^ 32 - 1)] == some (none, [none]) &&
  -- Without a fragment all is as the headers say.
  (movieOf [{ begun with duration := 4 }] [trex 1, mehd 0 77] []).map (fun m => (m.duration, m.tracks.map (·.duration))) == some (some 50, [some 4])

/-- spec 068 FR1, FR16 (8.8.3.1, 8.8.8): a track that no `trex` is for, a run that ends early or begins in front of the file, and more samples than somebody wants, also in runs that say billions; what is for a track that is not there is passed over. -/
def fragments_that_are_wrong_are_named : Bool :=
  let why (extends_ : List ByteArray) (own : List ByteArray) (most : Nat := 3) := let t := trackOf (begun) extends_ [moof 1 [traf own]] most; (t.noSamples, t.samples.size)
  why [trex 2] [tfhd, trun 1] == (some (.table "trex"), 0) && why [trex 1] [tfhd, trun 2 0x200 [u32 1]] == (some (.table "trun"), 0) && why [trex 1] [tfhd, trun 1 0x1 [s32 (-2 ^ 31)]] == (some (.table "trun"), 0) &&
  why [trex 1] [tfhd, trun 3] == (some .tooMany, 0) && why [trex 1] [tfhd, trun 2] == (none, 3) && why [trex 1] [tfhd, trun (2 ^ 32 - 1)] == (some .tooMany, 0) && why [trex 1] [tfhd 2, trun 1] == (none, 1) && why [trex 1] [trun 1] == (none, 1)

end Mp4.FragmentsTest

open Mp4.FragmentsTest

#guard fragments_add_samples
#guard flags_say_how_many_fields_there_are
#guard data_have_an_origin
#guard data_go_with_the_number_of_their_fragment
#guard fragments_have_times
#guard fragments_have_pauses
#guard movies_have_a_duration
#guard fragments_that_are_wrong_are_named
