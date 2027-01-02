import Heif.ReadTest
import Heif.Sequence
import Mp4.FragmentsTest

/-!
# Tests of image sequences

Files are put together here from three pictures of 8 by 8 pixels that libaom wrote, the second and the third made from the one before, and from the single pictures of `Codecs.Av1.DecodeTest`. What a file shows is said by the
texts; where a browser was asked the same, the comment names the file in `tests/profiles/heif/features.txt`.
-/

namespace Heif.SequenceTest

open Raster Raster.Sdl Mp4 Codecs.Av1.DecodeTest
open Mp4.TracksTest (Made sizes)
open Heif.ReadTest (u8 u16 u32 s32 join full)

/-- Three temporal units: a key frame with a sequence header, and two frames that take from the one before. -/
def first : ByteArray := ⟨#[0x12, 0, 0x0a, 9, 0, 0, 0, 1, 0x17, 0xe7, 0xd7, 0xc0, 2, 0x32, 0x18, 0x10, 0, 0x8d, 0x80, 0, 2, 0, 0x80, 0x60, 0xac, 0x81, 0x88, 0xa9, 0xaa, 0xd6, 0xff, 0x77, 0x25, 0xc3, 0xc4, 0x54, 0xd4, 7, 0x90]⟩
def second : ByteArray := ⟨#[0x12, 0, 0x32, 0x12, 0x30, 3, 0xc0, 0x80, 0, 0, 0x56, 0xbc, 0, 0, 2, 0x20, 0, 0x1e, 0x88, 0x39, 0x67, 0x80]⟩
def third : ByteArray := ⟨#[0x12, 0, 0x32, 0x17, 0x30, 4, 1, 4, 0, 0, 0x56, 0xbc, 0, 0, 2, 0xa0, 0, 0x24, 0xe3, 9, 0xa2, 0x3a, 0x5a, 0x88, 0x31, 0x9a, 0x72]⟩

/-- The first row of the luma of each, as dav1d and libaom decode them. -/
def rows : List (List Nat) := [[40, 50, 60, 70, 80, 90, 101, 110], [52, 62, 72, 82, 92, 102, 113, 122], [23, 30, 46, 54, 104, 114, 125, 134]]

def av1C (own : ByteArray := .empty) : ByteArray := boxBytes "av1C" (⟨#[0x81, 0, 0x0c, 0]⟩ ++ own)
def auxi (type : String) : ByteArray := full "auxi" 0 0 (type.toUTF8.push 0)
def alphaName : String := "urn:mpeg:mpegB:cicp:systems:auxiliary:alpha"

/-- A sample entry for pictures, with its boxes. -/
def entry (boxes : List ByteArray := [av1C]) (type : String := "av01") (width height : Nat := 8) : ByteArray :=
  boxBytes type (join ([⟨#[0, 0, 0, 0, 0, 0]⟩, u16 1, u16 0, u16 0, u32 0, u32 0, u32 0, u16 width, u16 height, u32 0x480000, u32 0x480000, u32 0, u16 1, ⟨Array.replicate 32 0⟩, u16 24, u16 0xFFFF] ++ boxes))

/-- A track of pictures of 3 units each, of which 10 are a second, in one chunk. It says no size for them. -/
def track (samples : List ByteArray) (change : Made → Made := fun one => one) : List ByteArray × (Nat → Made) := (samples, fun start => change {
  flags := 11, timescale := 10, handler := "pict", entries := [entry], size := (0, 0)
  tables := { durations := [(samples.length, 3)], runs := [(1, samples.length, 1)], chunks := [start], sizes := sizes (samples.map (·.size)), sync := some [1] } })

/-- A file with these tracks behind a `MetaBox`, if there is one, in a movie with this matrix and with more boxes. -/
def file (tracks : List (List ByteArray × (Nat → Made))) (brands : List String := ["avis", "msf1", "miaf"]) (items : List ByteArray := []) (matrix : List Int := [65536, 0, 0, 0, 65536, 0]) (more : List ByteArray := []) : ByteArray :=
  let ftyp := boxBytes "ftyp" (join ((brands.take 1).map (u32 <| code ·) ++ [u32 0] ++ brands.map (u32 <| code ·)))
  let mvhd := full "mvhd" 0 0 (join ([u32 1, u32 2, u32 10, u32 0, u32 65536, u16 256, u16 0, u32 0, u32 0] ++ (matrix ++ [0, 0, 0x40000000]).map s32 ++ List.replicate 6 (u32 0) ++ [u32 9]))
  let head (start : Nat) : ByteArray :=
    let (all, _) := tracks.foldl (init := (([] : List ByteArray), start)) fun (all, at_) (samples, make) => (all ++ [(make at_).box], at_ + (samples.map (·.size)).sum)
    join ([ftyp] ++ items ++ [boxBytes "moov" (join (mvhd :: all ++ more)), u32 8, u32 (code "mdat")])
  head (head 0).size ++ join (tracks.flatMap (·.1))

def three : List ByteArray := [first, second, third]
def moving (change : Made → Made := fun one => one) : ByteArray := file [track three change]

/-- What a file shows by an element, or by what somebody asks for. -/
def chosen (data : ByteArray) (asked : Option Asked := none) (limits : Images.Limits := {}) : Except Stop (File × File.Chosen) := do
  let f ← open_ data .text limits
  return (f, ← f.choose (asked.getD f.ofElement))
def why (data : ByteArray) (asked : Option Asked := none) (limits : Images.Limits := {}) : Option Stop := match chosen data asked limits with | .ok _ => none | .error why => some why

/-- The samples that a sequence shows, one after the other, with their seconds. -/
def parts (data : ByteArray) : List (Option Nat × Rat) := match chosen data with
  | .ok (_, .sequence _ own) => own.parts.map fun one => (one.sample, one.seconds)
  | _ => []

/-- The pictures of samples, one after the other from one decoder: what a function makes of each. -/
def pictures {α : Type} (data : ByteArray) (samples : List Nat) (of : Item → α) : Except NoTrack (List α) := match chosen data with
  | .ok (f, .sequence _ own) => do
    let (all, _) ← samples.foldlM (init := (([] : List α), Sequence.State.start {})) fun (all, s) sample => do
      let (item, s) ← own.picture f.around f.limits sample s
      return (all ++ [of item], s)
    return all
  | _ => .error .missing

/-- The first row of a plane, and of the transparency. -/
def rowOf (plane : Nat) (own : Item) : List Nat := (List.range own.image.width).map fun x => (own.image.sample plane x 0).toNat
def alphaRow (own : Item) : List Nat := (List.range own.image.width).map fun x => (own.image.alpha x 0).toNat

deriving instance BEq for Except

/-- spec 066 FR5 (ISO/IEC 23008-12, 7.1, 7.3; AVIF 6.3): a file whose first brand is `avis` shows its track in an element, and every other one its primary item. Files 221 to 224. -/
def sequences_are_shown : Bool :=
  let still := ReadTest.file [ReadTest.small 1]
  let items := (fileBoxes still).all.filterMap fun box => if box.type == code "meta" then some (still.extract box.start box.stop) else none
  let isStill (data : ByteArray) (asked : Option Asked := none) : Bool := (chosen data asked).toOption.any fun (_, own) => own matches .item 1 _
  let isMoving (data : ByteArray) (asked : Option Asked := none) : Bool := (chosen data asked).toOption.any fun (_, own) => own matches .sequence 1 _
  -- The bytes of the item are not there in these files, since they stand at another place: only the choice is looked at.
  parts (moving) == [(some 0, 3/10), (some 1, 3/10), (some 2, 3/10)] && pictures moving [0, 1, 2] (rowOf 0) == .ok rows && isMoving (file [track three] (items := items)) &&
  isStill still && why (file [track three] ["avif", "avis", "miaf"]) == some .noItems && isMoving (file [track three] ["avif", "avis", "miaf"]) (some .moving) && isMoving (file [track three] ["avif"]) (some (.track 1)) &&
  -- A still picture is asked of a file that has none, whatever its brands are.
  [Asked.still, .any].all (fun asked => why moving (some asked) == some .noItems && why (file [track three] ["avis", "avif", "miaf"]) (some asked) == some .noItems) &&
  why still (some .moving) == some (.track 0 .missing) && why (file [track three] ["msf1", "miaf"]) == some .brand && why still (some (.track 1)) == some (.track 1 .missing) && isStill still (some (.item 1))

/-- spec 066 FR5 (ISO/IEC 14496-12, 8.6.2): a picture in the middle is decoded from the last one before it with which decoding can begin, and one behind that goes on. -/
def pictures_come_in_any_order : Bool :=
  let again : ByteArray := file [track [first, second, first, second, third] fun own => { own with tables := { own.tables with sync := some [1, 3] } }]
  pictures moving [2, 0, 1, 1] (rowOf 0) == .ok [rows[2]!, rows[0]!, rows[1]!, rows[1]!] && pictures again [4, 1, 3, 2, 0] (rowOf 0) == .ok [rows[2]!, rows[1]!, rows[1]!, rows[0]!, rows[0]!] &&
  -- With a wrong box for these samples the decoder has nothing to take from.
  (pictures (moving fun own => { own with tables := { own.tables with sync := none } }) [1] (rowOf 0)).toOption.isNone

/-- spec 066 FR5 (ISO/IEC 23008-12, 7.3; ISO/IEC 23000-22, 8.6): edits say what is shown, how often and for how long. Files 233 to 241. -/
def sequences_have_edits : Bool :=
  let of (flags duration : Nat) (edits : List (Nat × Int × Int × Nat)) := moving fun own => { own with duration, edits := some (0, flags, edits) }
  let plays (data : ByteArray) : Option (Option Rat) := match chosen data with | .ok (_, .sequence _ own) => some (own.color.track.plays own.scale) | _ => none
  let all : List (Option Nat × Rat) := [(some 0, 3/10), (some 1, 3/10), (some 2, 3/10)]
  parts (of 0 9 [(9, 0, 1, 0)]) == all && plays (of 0 9 [(9, 0, 1, 0)]) == some (some 1) && plays (of 1 18 [(9, 0, 1, 0)]) == some (some 2) && plays (of 1 22 [(9, 0, 1, 0)]) == some (some (22/9)) &&
  plays (of 1 (2 ^ 32 - 1) [(9, 0, 1, 0)]) == some none && parts (of 0 18 [(9, 0, 1, 0), (9, 0, -1, 0)]) == all ++ all.reverse && parts (of 0 14 [(5, -1, 1, 0), (9, 0, 1, 0)]) == (none, 5/10) :: all &&
  parts (of 0 6 [(6, 3, 1, 0)]) == all.drop 1

/-- spec 066 FR5 (ISO/IEC 23008-12, 7.3): with edits that show one picture or none a track is no sequence in time: all pictures count, but for those that are hidden. File 271. -/
def galleries_have_all_pictures : Bool :=
  let of (change : Made → Made) : Option (Bool × List Nat) := match chosen (moving change) with | .ok (_, .sequence _ own) => some (own.isTimed, own.gallery) | _ => none
  let edits (all : List (Nat × Int × Int × Nat)) (own : Made) : Made := { own with edits := some (0, 0, all) }
  of id == some (true, [0, 1, 2]) && of (edits [(9, 0, 1, 0)]) == some (true, [0, 1, 2]) && of (edits [(3, 3, 1, 0)]) == some (false, [0, 1, 2]) && of (edits [(5, -1, 1, 0)]) == some (false, [0, 1, 2]) && of (edits []) == some (false, [0, 1, 2]) &&
  -- The same picture twice is one of them.
  of (edits [(3, 3, 1, 0), (3, 3, 1, 0)]) == some (false, [0, 1, 2]) &&
  -- The least offset hides a picture beside a box whose least one is another. Without that box it is shown very early. Files 298 and 438.
  (let hidden (more : List ByteArray) := of (fun own => { edits [(3, 0, 1, 0)] own with tables := { own.tables with offsets := some (1, [(1, 0), (1, -2 ^ 31), (1, 0)]), more } })
  hidden [full "cslg" 0 0 (join [u32 0, u32 0, u32 0, u32 0, u32 9])] == some (false, [0, 2]) && hidden [] == some (false, [1, 0, 2]))

/-- spec 066 FR5 (ISO/IEC 23008-12, 7.5.3, 6.9.1): the transparency is another track, by its reference and its name, and each picture gets the one of its time. Files 243 to 247. -/
def sequences_are_transparent : Bool :=
  let alpha (samples : List ByteArray) (change : Made → Made := fun one => one) := track samples fun own => change { own with id := 2, flags := 9, handler := "auxv", references := [("auxl", [1])], entries := [entry [av1C, auxi alphaName]] }
  let of (data : ByteArray) := pictures data [0, 1, 2] fun one => if one.image.alpha?.isSome then some (alphaRow one) else none
  of (file [track three, alpha three]) == .ok (rows.map some) && of (file [alpha three, track three]) == .ok (rows.map some) && of moving == .ok [none, none, none] &&
  -- Twice as long each, so that the first one is there for two pictures; and one that has fewer pictures.
  of (file [track three, alpha three fun own => { own with timescale := 5 }]) == .ok [some rows[0]!, some rows[0]!, some rows[1]!] && of (file [track three, alpha [first]]) == .ok [some rows[0]!, some rows[0]!, some rows[0]!] &&
  -- One for something else, one for another track, one without a name, and one that is off.
  [fun (own : Made) => { own with entries := [entry [av1C, auxi "urn:example:depth"]] }, fun own => { own with references := [("auxl", [3])] }, fun own => { own with entries := [entry] },
    fun own => { own with flags := 8 }].all (fun change => of (file [track three, alpha three change]) == .ok [none, none, none]) &&
  of (file [track three, alpha three fun own => { own with handler := "pict" }]) == .ok (rows.map some) &&
  pictures (file [track three fun own => { own with references := [("prem", [2])] }, alpha three]) [0] (·.isPremultiplied) == .ok [true] && pictures (file [track three, alpha three]) [0] (·.isPremultiplied) == .ok [false]

/-- spec 066 FR5 (ISO/IEC 23000-22, 6.6, 7.4.3; ISO/IEC 14496-12, 8.3.2.3, 12.1.4.1): a track cuts, turns and mirrors its pictures, in this order, and says how large they are. Files 228 to 231. -/
def sequences_are_laid : Bool :=
  let corner (own : Item) : List Nat := [(0, 0), (own.image.width - 1, 0), (0, own.image.height - 1)].map fun (x, y) => (own.image.sample 0 x y).toNat
  let of (matrix : List Int) := pictures (moving fun own => { own with matrix := matrix ++ [0, 0, 0x40000000] }) [0] corner
  let one : Int := 65536
  -- The corners of the picture: 40 and 110 above, 75 and 144 below. A quarter clockwise brings the lower left one to the upper left.
  of [one, 0, 0, 0, one, 0] == .ok [[40, 110, 75]] && of [0, one, 0, -one, 0, 0] == .ok [[75, 40, 144]] && of [-one, 0, 0, 0, -one, 0] == .ok [[144, 75, 110]] && of [0, -one, 0, one, 0, 0] == .ok [[110, 144, 40]] &&
  of [-one, 0, 0, 0, one, 0] == .ok [[110, 40, 144]] && of [one, 0, 0, 0, -one, 0] == .ok [[75, 144, 40]] && of [0, one, 0, one, 0, 0] == .ok [[40, 75, 110]] && of [0, -one, 0, -one, 0, 0] == .ok [[144, 110, 75]] &&
  (let why (matrix : List Int) := why (moving fun own => { own with matrix := matrix ++ [0, 0, 0x40000000] }); why [2 * one, 0, 0, 0, one, 0] == some (.track 1 .wrong) && why [one, 1, 0, 0, one, 0] == some (.track 1 .wrong) && why [one, 0, 1, 0, one, 0] == some (.track 1 .wrong)) &&
  -- That of the movie comes behind that of the track: a quarter, and then mirrored.
  pictures (file [track three fun own => { own with matrix := [0, one, 0, -one, 0, 0, 8 * one, 0, 0x40000000] }] (matrix := [-one, 0, 0, 0, one, 0])) [0] corner == .ok [[40, 75, 110]] &&
  -- The four pixels in the upper left, and then turned.
  let clap := boxBytes "clap" (join [u32 4, u32 1, u32 2, u32 1, s32 (-2), u32 1, s32 (-3), u32 1])
  let cut (matrix : List Int) := pictures (moving fun own => { own with matrix := matrix ++ [0, 0, 0x40000000], entries := [entry [av1C, clap]] }) [0] fun own => (own.image.width, own.image.height, rowOf 0 own)
  cut [one, 0, 0, 0, one, 0] == .ok [(4, 2, [40, 50, 60, 70])] && cut [0, one, 0, -one, 0, 0] == .ok [(2, 4, [45, 40])] &&
  pictures (moving fun own => { own with entries := [entry [av1C, boxBytes "clap" (join [u32 9, u32 1, u32 2, u32 1, u32 0, u32 1, u32 0, u32 1])]] }) [0] corner == .error .wrong &&
  -- The size of the header, 64 by 48, and the other way round after a quarter of a turn; else that of the pixels.
  let shown (size : Nat × Nat) (flags : Nat) (change : Made → Made := fun one => one) := pictures (moving fun own => change { own with flags, size }) [0] (·.picture.display?)
  shown (64, 48) 3 == .ok [some (64, 48)] && shown (64, 48) 3 (fun own => { own with matrix := [0, one, 0, -one, 0, 0, 0, 0, 0x40000000] }) == .ok [some (48, 64)] &&
  -- Where the same numbers are only a shape, 8 by 8 pixels get it: 4 to 3, 2 to 1, 1 to 2 and 1 to 1, and after a quarter of a turn 1 to 2. It is that of the part which an aperture leaves, here 4 by 2. File 296.
  shown (64, 48) 11 == .ok [some (11, 8)] && shown (2, 1) 11 == .ok [some (16, 8)] && shown (1, 2) 11 == .ok [some (8, 16)] && shown (5, 5) 11 == .ok [none] && shown (0, 1) 11 == .ok [none] &&
  shown (2, 1) 11 (fun own => { own with matrix := [0, one, 0, -one, 0, 0, 0, 0, 0x40000000] }) == .ok [some (8, 16)] && shown (1, 1) 11 (fun own => { own with entries := [entry [av1C, clap]] }) == .ok [some (4, 4)] &&
  shown (1, 1) 11 (fun own => { own with entries := [entry [av1C, boxBytes "pasp" (u32 2 ++ u32 1)]] }) == .ok [none] &&
  pictures moving [0] (·.picture.display?) == .ok [none] && pictures (moving fun own => { own with entries := [entry [av1C, boxBytes "pasp" (u32 2 ++ u32 1)]] }) [0] (·.picture.display?) == .ok [some (16, 8)] &&
  -- Pixels that are twice as wide are twice as high after a quarter of a turn.
  pictures (moving fun own => { own with matrix := [0, one, 0, -one, 0, 0, 0, 0, 0x40000000], entries := [entry [av1C, boxBytes "pasp" (u32 2 ++ u32 1)]] }) [0] (·.picture.display?) == .ok [some (8, 16)] &&
  -- A size goes before the shape of a pixel. File 231.
  shown (64, 48) 3 (fun own => { own with entries := [entry [av1C, boxBytes "pasp" (u32 2 ++ u32 1)]] }) == .ok [some (64, 48)]

/-- spec 066 FR5 (ISO/IEC 14496-12, 12.1.5.1; ISO/IEC 23000-22, 7.3.6.4): the colors of a track are those of its entry, or those of its frames. -/
def sequences_have_colors : Bool :=
  let of (boxes : List ByteArray) (type : ByteArray := first) := pictures (file [track [type] fun own => { own with entries := [entry (av1C :: boxes)] }]) [0] fun own => (own.colors.primaries, own.colors.transfer, own.colors.matrix, own.colors.isFull, own.profile, own.light)
  of [(ReadTest.nclx 9 16 9 false).2] == .ok [(9, 16, 9, false, none, none)] && of [(ReadTest.nclx 2 2 6 true).2] == .ok [(1, 13, 6, true, none, none)] && of [] == .ok [(1, 13, 5, false, none, none)] &&
  of [boxBytes "colr" (u32 (code "prof") ++ ⟨#[1, 2, 3]⟩), boxBytes "clli" (u16 1000 ++ u16 400)] == .ok [(1, 13, 5, false, some ⟨#[1, 2, 3]⟩, some (1000, 400))]

/-- spec 066 FR5 (`av1-isobmff`, 2.3.4): a decoder gets what the configuration has before the first sample: here the sequence header, which the samples do not have. -/
def configurations_are_decoded : Bool :=
  let header := first.extract 2 13
  let rest := first.extract 0 2 ++ first.extract 13 first.size
  pictures (file [track [rest, second, third] fun own => { own with entries := [entry [av1C header]] }]) [0, 1, 2] (rowOf 0) == .ok rows &&
  pictures (file [track [rest, second, third]]) [0] (rowOf 0) == .error (.codec 0)

/-- spec 066 FR5 (`av1-isobmff`, 2.3.4): a stream ends where the samples go by another entry, and the next one begins with what the configuration of that has: here the header of another picture, without which its sample is none. -/
def streams_begin_with_their_entry : Bool :=
  let (header, rest) := (slope.extract 2 9, slope.extract 0 2 ++ slope.extract 9 slope.size)
  let of (config : ByteArray) := pictures (file [track [first, rest, rest] fun own => { own with entries := [entry, entry [av1C config]], tables := { own.tables with
    runs := [(1, 1, 1), (2, 2, 2)], chunks := own.tables.chunks.flatMap fun start => [start, start + first.size], sync := some [1, 2, 3] } }]) [0, 1, 2] (rowOf 0)
  let other := (ReadTest.luma[0]?).getD []
  of header == .ok [rows[0]!, other, other] && of .empty != of header

/-- spec 066 FR5 (`av1-isobmff`, 2.3.4; AV1, 6.7.3): the light levels of the stream go before those of the box, those of the last sample that has any, and where it has none the box says them. -/
def light_is_that_of_the_stream : Bool :=
  let cll (most mean : Nat) : ByteArray := ⟨#[0x2a, 6, 1]⟩ ++ u16 most ++ u16 mean ++ u8 0x80
  let clli := boxBytes "clli" (u16 1000 ++ u16 400)
  let with_ (own : ByteArray) (at_ : Nat) (light : ByteArray) : ByteArray := own.extract 0 at_ ++ light ++ own.extract at_ own.size
  let of (samples : List ByteArray) (boxes : List ByteArray) := pictures (file [track samples fun own => { own with entries := [entry boxes] }]) [0, 1, 2] (·.light)
  of three [av1C, clli] == .ok [some (1000, 400), some (1000, 400), some (1000, 400)] && of three [av1C] == .ok [none, none, none] &&
  of three [av1C (cll 2000 500), clli] == .ok [some (2000, 500), some (2000, 500), some (2000, 500)] && of [first, with_ second 2 (cll 7 6), third] [av1C (cll 2000 500), clli] == .ok [some (2000, 500), some (7, 6), some (7, 6)] &&
  Codecs.Av1.light? (cll 1 2 ++ cll 3 4) == some (3, 4) && Codecs.Av1.light? .empty == none && Codecs.Av1.light? ((cll 3 4).extract 0 5) == none && Codecs.Av1.light? first == none

/-- spec 066 FR5 (`av1-isobmff`, 2.4; AV1, 5.3.1): the last OBU of a sample can leave out its size. It has all bytes that are left then, also where it is a light level. -/
def light_can_go_to_the_end : Bool :=
  let last (most mean : Nat) : ByteArray := ⟨#[0x28, 1]⟩ ++ u16 most ++ u16 mean ++ u8 0x80
  let of (samples : List ByteArray) := pictures (file [track samples fun own => { own with entries := [entry [av1C]] }]) [0, 1, 2] (·.light)
  Codecs.Av1.light? (last 1000 400) == some (1000, 400) && Codecs.Av1.light? (⟨#[0x2a, 6, 1]⟩ ++ u16 1 ++ u16 2 ++ u8 0x80 ++ last 3 4) == some (3, 4) &&
  Codecs.Av1.light? ((last 1000 400).extract 0 4) == none && of [first, second, third ++ last 9 8] == .ok [none, none, some (9, 8)]

/-- spec 066 FR5 (ISO/IEC 23000-22, 7.2.2.3; ISO/IEC 23008-12, 10.3.1.2; `av1-isobmff`, 2.1; ISO/IEC 14496-12, 8.8): pictures that come in fragments of the movie. File 259. -/
def fragments_have_pictures : Bool :=
  let none_ : List ByteArray × (Nat → Made) := ([], fun _ => { flags := 11, timescale := 10, handler := "pict", entries := [entry], tables := Mp4.TracksTest.noSamplesYet })
  let moof (number : Nat) (samples : List ByteArray) (isFirst : Bool) : ByteArray :=
    let of (offset : Nat) := FragmentsTest.moof number [FragmentsTest.traf [FragmentsTest.tfhd, FragmentsTest.trun samples.length (if isFirst then 0x205 else 0x201) ([s32 offset] ++ (if isFirst then [u32 0] else []) ++ samples.map fun one => u32 one.size)]]
    of ((of 0).size + 8) ++ boxBytes "mdat" (join samples)
  let data := file [none_] (more := [boxBytes "mvex" (FragmentsTest.trex 1)]) ++ moof 1 [first] true ++ moof 2 [second, third] false
  pictures data [0, 1, 2] (rowOf 0) == .ok rows && pictures data [2, 0] (rowOf 0) == .ok [rows[2]!, rows[0]!] && parts data == [(some 0, 3/10), (some 1, 3/10), (some 2, 3/10)]

/-- spec 066 FR5 (ISO/IEC 23000-22, 6.6; ISO/IEC 23008-12, 7.5.2, 7.5.3.1; ISO/IEC 14496-12, 8.3.2.3): which track is shown: the first one of pictures that can be read, is on and is there for itself. Files 225, 248 to 256. -/
def tracks_are_chosen : Bool :=
  let of (tracks : List (List ByteArray × (Nat → Made))) : Option Nat := match chosen (file tracks) with | .ok (_, .sequence id _) => some id | _ => none
  let another (change : Made → Made) := track three fun own => change { own with id := 2 }
  of [track three, another id] == some 1 && of [another id, track three] == some 2 && of [track three, another fun own => { own with flags := 11 }] == some 1 && of [track three fun own => { own with flags := 9 }, another id] == some 2 &&
  of [track three fun own => { own with flags := 9 }, another fun own => { own with flags := 9 }] == some 1 && of [another fun own => { own with flags := 2 }, track three] == some 1 && of [another fun own => { own with references := [("thmb", [1])] }, track three] == some 1 &&
  of [another fun own => { own with references := [("auxl", [1])] }, track three] == some 1 && of [another fun own => { own with handler := "meta" }, track three] == some 1 && of [another fun own => { own with handler := "vide" }, track three] == some 2 &&
  -- One that nothing here can decode is passed over: another codec, no configuration, samples that no entry is for, and tables that say nothing.
  [fun (own : Made) => { own with entries := [entry [av1C] "avc1"] }, fun own => { own with entries := [entry []] }, fun own => { own with entries := [] }, fun own => { own with entries := [boxBytes "av01" (u32 0 ++ u32 1)] },
    fun own => { own with tables := { own.tables with chunks := [] } }, fun own => { own with timescale := 0 }].all (fun change => of [another change, track three] == some 1) &&
  -- What an entry says that no sample goes by counts for nothing: neither its type nor its size.
  of [another fun own => { own with entries := [entry, entry [av1C] "avc1"] }, track three] == some 2 &&
  why (moving fun own => { own with entries := [entry, entry (width := 9) (height := 9)] }) none { side := some 8 } == none &&
  why (file [another fun own => { own with entries := [entry [av1C] "avc1"] }]) == some (.track 2 .unknown) && why (file [another fun own => { own with handler := "meta" }]) (some (.track 2)) == some (.track 2 .noPictures) &&
  why (file [another fun own => { own with timescale := 0 }]) == some (.track 2 .wrong) && why (file [another fun own => { own with tables := { own.tables with chunks := [] } }]) == some (.track 2 (.noSamples (.table "stsc"))) &&
  why moving none { frames := some 2 } == some (.track 1 (.noSamples .tooMany)) && why moving none { frames := some 3 } == none

/-- spec 066 FR5: what is wrong with a sample is said with its number: bytes that are not there, that are none of a frame, and a picture that is too large. -/
def samples_say_what_is_wrong : Bool :=
  pictures (moving fun own => { own with tables := { own.tables with chunks := [2 ^ 31] } }) [0] (rowOf 0) == .error (.noData 0 .range) && pictures (file [track [first, second.extract 0 9, third]]) [0, 1] (rowOf 0) == .error (.codec 1) &&
  pictures (file [track [first, ⟨#[0x12, 0]⟩]]) [1] (rowOf 0) == .error (.codec 1) &&
  why moving none { pixels := some 63 } == some (.track 1 (.limit .pixels)) && why moving none { side := some 7 } == some (.track 1 (.limit .side)) && why moving none { pixels := some 64, side := some 8 } == none &&
  -- An entry that says less than its samples have, which are shown as they are: files 324 and 325. A limit is for each of them.
  (let of (limits : Images.Limits) : Except NoTrack (Nat × Nat) := match chosen (moving fun own => { own with entries := [entry (width := 4) (height := 4)] }) none limits with
    | .ok (f, .sequence _ own) => (own.picture f.around f.limits 0 (.start f.limits)).map fun (one, _) => (one.image.width, one.image.height)
    | _ => .error .missing
  of {} == .ok (8, 8) && of { side := some 8, pixels := some 64 } == .ok (8, 8) && of { side := some 7 } == .error (.limit .side) && of { pixels := some 63 } == .error (.limit .pixels))

/-- spec 066 FR5, spec 068 FR17 (av1-isobmff, section 5): what a media type says of a track: by the header in front of its samples, which its configuration can have or the first of them, and by the numbers of
its box before those of the header. -/
def tracks_have_their_string : Bool :=
  let of (change : Made → Made) (samples : List ByteArray := three) : Option (Option String) := match chosen (file [track samples change]) with
    | .ok (f, .sequence _ own) => some (own.color.codecs? f.around)
    | _ => none
  let colr (full : Nat) : ByteArray := boxBytes "colr" (join ["nclx".toUTF8, u16 9, u16 16, u16 9, u8 (128 * full)])
  let header := first.extract 2 (first.size)
  of id == some (some "av01.0.00M.08") && of (fun own => { own with entries := [entry [av1C, colr 0]] }) == some (some "av01.0.00M.08.0.110.09.16.09.0") &&
  of (fun own => { own with entries := [entry [av1C, colr 1]] }) == some (some "av01.0.00M.08.0.110.09.16.09.1") && of (fun own => { own with entries := [entry [av1C header]] }) [second] == some (some "av01.0.00M.08") &&
  of id [second] == some none

end Heif.SequenceTest

open Heif.SequenceTest

#guard sequences_are_shown
#guard pictures_come_in_any_order
#guard sequences_have_edits
#guard galleries_have_all_pictures
#guard tracks_have_their_string
#guard sequences_are_transparent
#guard sequences_are_laid
#guard sequences_have_colors
#guard configurations_are_decoded
#guard streams_begin_with_their_entry
#guard light_is_that_of_the_stream
#guard light_can_go_to_the_end
#guard fragments_have_pictures
#guard tracks_are_chosen
#guard samples_say_what_is_wrong
