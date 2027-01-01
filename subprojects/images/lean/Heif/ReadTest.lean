import Codecs.Av1.DecodeTest
import Heif.Sequence

/-!
# Tests of images in files of boxes

Files are put together here from two coded pictures of `Codecs.Av1.DecodeTest`, 8 by 8 and 16 by 8 pixels with chroma for each four of them. What a file shows is said by the texts; where a browser was asked the same,
the comment names the file in `tests/profiles/heif/features.txt`.
-/

namespace Heif.ReadTest

open Raster Raster.Sdl Mp4 Codecs.Av1.DecodeTest

def u8 (n : Nat) : ByteArray := ⟨#[n.toUInt8]⟩
def u16 (n : Nat) : ByteArray := bigEndianBytes 2 n
def u32 (n : Nat) : ByteArray := bigEndianBytes 4 n
def s16 (n : Int) : ByteArray := u16 (n % 2 ^ 16).toNat
def s32 (n : Int) : ByteArray := u32 (n % 2 ^ 32).toNat
def join (all : List ByteArray) : ByteArray := all.foldl (· ++ ·) .empty
def full (type : String) (version flags : Nat) (body : ByteArray) : ByteArray := boxBytes type (u32 (version * 2 ^ 24 + flags) ++ body)

/-- An item: its data, which stand behind the `MetaBox` (0) or in it (1), and its properties, each with whether it is essential. -/
structure Part where
  id : Nat
  type : String := "av01"
  data : ByteArray
  properties : List (Bool × ByteArray)
  method : Nat := 0
  flags : Nat := 0
  protection : Nat := 0

/-- A file with one `MetaBox`. -/
def file (parts : List Part) (references : List (String × Nat × List Nat) := []) (groups : List (String × List Nat) := []) (primary : Option Nat := some 1) (handler : String := "pict")
    (brands : List String := ["avif", "mif1", "miaf"]) : ByteArray :=
  let ftyp := boxBytes "ftyp" (join ((brands.take 1).map (u32 <| code ·) ++ [u32 0] ++ brands.map (u32 <| code ·)))
  let boxes := parts.flatMap (·.properties.map (·.2))
  let metaAt (start : Nat) : ByteArray :=
    let place (method : Nat) := (parts.filter (·.method = method)).foldl (init := (if method = 0 then start else 0, [])) (fun (at_, all) one => (at_ + one.data.size, (one.id, at_) :: all)) |>.2
    let offsets := place 0 ++ place 1
    full "meta" 0 0 (join ([full "hdlr" 0 0 (join [u32 0, u32 (code handler), u32 0, u32 0, u32 0, u8 0])] ++
      primary.toList.map (fun id => full "pitm" 0 0 (u16 id)) ++
      [full "iloc" 1 0 (join (⟨#[0x44, 0]⟩ :: u16 parts.length :: parts.map fun one => join [u16 one.id, u16 one.method, u16 0, u16 1, u32 ((offsets.lookup one.id).getD 0), u32 one.data.size])),
       full "iinf" 0 0 (join (u16 parts.length :: parts.map fun one => full "infe" 2 one.flags (join [u16 one.id, u16 one.protection, u32 (code one.type), u8 0]))),
       full "iref" 0 0 (join (references.map fun (type, from_, to) => boxBytes type (join (u16 from_ :: u16 to.length :: to.map u16)))),
       boxBytes "iprp" (boxBytes "ipco" (join boxes) ++ full "ipma" 0 0 (join (u32 parts.length :: (parts.foldl (init := (1, [])) (fun (first, all) one =>
         (first + one.properties.length, all ++ [join [u16 one.id, u8 one.properties.length, join (one.properties.zipIdx.map fun ((isEssential, _), i) => u8 (first + i + if isEssential then 128 else 0))]])) |>.2)))),
       boxBytes "idat" (join ((parts.filter (·.method = 1)).map (·.data))),
       boxBytes "grpl" (join (groups.map fun (type, all) => full type 0 0 (join (u32 99 :: u32 all.length :: all.map u32))))]))
  let start := ftyp.size + (metaAt 0).size + 8
  join [ftyp, metaAt start, boxBytes "mdat" (join ((parts.filter (·.method = 0)).map (·.data)))]

def ispe (w h : Nat) : Bool × ByteArray := (false, full "ispe" 0 0 (u32 w ++ u32 h))
def av1C : Bool × ByteArray := (true, boxBytes "av1C" ⟨#[0x81, 0, 0x0c, 0]⟩)
def pixi (bits : List Nat) : Bool × ByteArray := (false, full "pixi" 0 0 (join (u8 bits.length :: bits.map u8)))
def irot (angle : Nat) : Bool × ByteArray := (true, boxBytes "irot" (u8 angle))
def imir (axis : Nat) : Bool × ByteArray := (true, boxBytes "imir" (u8 axis))
def clap (numbers : List Int) : Bool × ByteArray := (true, boxBytes "clap" (join (numbers.map s32)))
def nclx (p t m : Nat) (isFull : Bool) : Bool × ByteArray := (false, boxBytes "colr" (join [u32 (code "nclx"), u16 p, u16 t, u16 m, u8 (if isFull then 128 else 0)]))
def auxC (type : String) : Bool × ByteArray := (true, full "auxC" 0 0 (type.toUTF8.push 0))
def alphaName : String := "urn:mpeg:mpegB:cicp:systems:auxiliary:alpha"

def small (id : Nat) (more : List (Bool × ByteArray) := []) : Part := { id, data := slope, properties := [ispe 8 8, av1C] ++ more }
def wide (id : Nat) (more : List (Bool × ByteArray) := []) : Part := { id, data := edges, properties := [ispe 16 8, av1C] ++ more }

/-- The item that a file shows, with its number; or why there is none. -/
def item? (data : ByteArray) (limits : Images.Limits := {}) : Except Stop (Nat × Item) := do
  match ← (← open_ data .text limits).choose .still with
  | .item id own => return (id, own)
  | .sequence id _ => throw (.noImage id)

/-- What a file shows: its item, how wide and how high it is, and the rows of each plane; or why nothing. -/
def shown (data : ByteArray) (limits : Images.Limits := {}) : Except Stop (Nat × Nat × Nat × List (List (List Nat))) := do
  let (id, own) ← item? data limits
  let rows (p : Codecs.Plane) := (List.range p.height).map fun y => (List.range p.width).map fun x => (p.sample x y).toNat
  return (id, own.image.width, own.image.height, own.image.planes.toList.map rows)

def why (data : ByteArray) (limits : Images.Limits := {}) : Option Stop := match shown data limits with
  | .error own => some own
  | .ok _ => none

/-- One plane of what a file shows, or nothing. -/
def plane (data : ByteArray) (p : Nat) : List (List Nat) := match shown data with
  | .ok (_, _, _, all) => all.getD p []
  | .error _ => []

def size (data : ByteArray) : Option (Nat × Nat) := match shown data with
  | .ok (_, w, h, _) => some (w, h)
  | .error _ => none

def rowsOf (width : Nat) (all : List Nat) : List (List Nat) := (List.range (all.length / width)).map fun y => (all.drop (y * width)).take width
/-- The planes of the small picture, row by row. -/
def luma : List (List Nat) := rowsOf 8 (slopeDecoded.getD 0 [])
def blue : List (List Nat) := rowsOf 4 (slopeDecoded.getD 1 [])
def broad : List (List Nat) := rowsOf 16 (edgesDecoded.getD 0 [])

/-- The columns of some rows from the right one on: what they are after a quarter of a turn, anti-clockwise. -/
def turned (rows : List (List Nat)) : List (List Nat) := (List.range (rows.head?.map (·.length) |>.getD 0)).reverse.map fun x => rows.map fun row => row.getD x 0

/-! ## Items -/

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.2 and 6.3; AVIF 2.1): the primary item is shown by its codec, whether its data stand in the `MetaBox` or behind it. Files 001 and 005. -/
def coded_items_are_decoded : Bool :=
  let samples := [luma, blue, rowsOf 4 (slopeDecoded.getD 2 [])]
  shown (file [small 1]) matches .ok (1, 8, 8, _) && [file [small 1], file [{ small 1 with method := 1 }], file [wide 2, small 1]].all fun data => (match shown data with
    | .ok (_, _, _, all) => all == samples
    | .error _ => false)

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.4.2): an item that says that it is hidden is for whoever asks for it by its number. Of alternatives the next one is shown, and a browser shows a primary item all the same. File 002. -/
def hidden_items_are_not_shown : Bool :=
  let hidden (id : Nat) : Part := { small id with flags := 1 }
  let of (data : ByteArray) (profile : Profile := .text) (asked : Asked := .still) : Except Stop Nat := do match ← (← open_ data profile).choose asked with | .item id _ => return id | .sequence id _ => return 100 + id
  let is (own : Except Stop Nat) (n : Nat) : Bool := own.toOption == some n
  why (file [hidden 1]) == some (.hidden 1) && is (of (file [hidden 1]) { showsHidden := true }) 1 && is (of (file [hidden 1]) .text (.item 1)) 1 && is (of (file [small 1, hidden 2]) .text (.item 2)) 2 && is (of (file [hidden 2, small 1])) 1 &&
  is (of (file [small 1, hidden 2] [] [("altr", [2, 1])])) 1 && is (of (file [small 1, hidden 2] [] [("altr", [2, 1])]) { showsHidden := true }) 2

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.2, 6.5.2, 6.5.3 and 10.2.2.2; ISO/IEC 14496-12, 8.11.14.1): why a file shows nothing. Files 003, 004, 012, 016, 045, 046, 048, 050 and 051; for 012 and 051 the browsers show the picture. -/
def files_say_what_is_wrong : Bool :=
  [(file [small 1] (primary := none), some .noPrimary), (file [small 1] (primary := some 7), some (.noImage 7)), (file [small 1] (handler := "soun"), some .noItems),
   (file [small 1] (brands := ["mif1", "miaf"]), some .brand), (file [small 1] (brands := ["mif1", "avif"]), none),
   (file [{ small 1 with protection := 1 }], some (.isProtected 1)), (file [{ small 1 with type := "zzzz" }], some (.unknown 1)),
   (file [small 1 [(true, boxBytes "zzzz" (u8 1))]], some (.unknown 1)), (file [small 1 [(false, boxBytes "zzzz" (u8 1))]], none),
   (file [{ small 1 with properties := [av1C] }], some (.wrong 1)), (file [{ small 1 with properties := [ispe 8 8] }], some (.wrong 1)),
   (file [{ small 1 with properties := [ispe 16 8, av1C] }], some (.wrong 1)), (file [{ small 1 with data := slope.extract 0 20 }], some (.codec 1)),
   (slope, some .brand), (.empty, some .brand)].all fun (data, expected) => why data == expected

/-- spec 066 FR9: an image beyond a limit is not decoded. -/
def limits_are_kept : Bool := why (file [small 1]) { side := some 7 } == some (.limit .side) && why (file [small 1]) { pixels := some 63 } == some (.limit .pixels) && why (file [small 1]) { side := some 8, pixels := some 64 } == none

/-! ## Properties that change an image -/

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.3, 6.5.10 and 6.5.12): turned anti-clockwise by so many quarters, mirrored, and both in the order that the item has, luma and chroma alike. Files 021 to 029. -/
def images_are_turned : Bool :=
  let once := turned luma
  plane (file [small 1 [irot 1]]) 0 == once && plane (file [small 1 [irot 1]]) 1 == turned blue && plane (file [small 1 [irot 2]]) 0 == turned once && plane (file [small 1 [irot 3]]) 0 == turned (turned once) &&
  plane (file [small 1 [imir 0]]) 0 == luma.reverse && plane (file [small 1 [imir 1]]) 0 == luma.map (·.reverse) && plane (file [small 1 [imir 1]]) 1 == blue.map (·.reverse) &&
  plane (file [small 1 [irot 1, imir 0]]) 0 == once.reverse && plane (file [small 1 [imir 0, irot 1]]) 0 == turned luma.reverse &&
  size (file [wide 1 [irot 1]]) == some (8, 16) && plane (file [wide 1 [irot 1]]) 0 == turned broad &&
  why (file [small 1 [irot 1, irot 1]]) == some (.wrong 1)

/-- spec 066 FR5 (ISO/IEC 14496-12, 12.1.4.1; ISO/IEC 23000-22, 7.3.6.7): an aperture is counted from the middle of the image, and has whole pixels. Behind an odd first column each pixel gets its own chroma. Files 030 to 036
and 270. -/
def images_are_cut : Bool :=
  -- Four columns and rows: the first are at 3.5 + offset - 1.5.
  let middle := (luma.drop 2 |>.take 4).map fun row => row.drop 2 |>.take 4
  plane (file [small 1 [clap [4, 1, 4, 1, 0, 1, 0, 1]]]) 0 == middle && plane (file [small 1 [clap [4, 1, 4, 1, 0, 1, 0, 1]]]) 1 == (blue.drop 1 |>.take 2).map (fun row => row.drop 1 |>.take 2) &&
  plane (file [small 1 [clap [8, 2, 8, 2, -2, 1, -4, 2]]]) 0 == (luma.take 4).map (·.take 4) &&
  -- From column 1 on: chroma of columns 1, 2, 3 is that of 0, 1, 1.
  plane (file [small 1 [clap [3, 1, 2, 1, -3, 2, -3, 1]]]) 0 == (luma.take 2).map (fun row => row.drop 1 |>.take 3) &&
  plane (file [small 1 [clap [3, 1, 2, 1, -3, 2, -3, 1]]]) 1 == List.replicate 2 [144, 125, 125] &&
  -- Turned first, and then cut in what is there.
  plane (file [small 1 [irot 1, clap [4, 1, 4, 1, -2, 1, -2, 1]]]) 0 == ((turned luma).take 4).map (·.take 4) &&
  [[7, 2, 4, 1, 0, 1, 0, 1], [3, 1, 4, 1, 0, 1, 0, 1], [4, 1, 4, 1, 3, 1, 0, 1], [0, 1, 4, 1, 0, 1, 0, 1], [4, 1, 4, 1, 0, -1, 0, 1], [4, 0, 4, 1, 0, 1, 0, 1]].all fun numbers => why (file [small 1 [clap numbers]]) == some (.wrong 1)

/-! ## Images of others -/

def grid (rows columns w h : Nat) : ByteArray := join [u8 0, u8 0, u8 (rows - 1), u8 (columns - 1), u16 w, u16 h]
def made (type : String) (data : ByteArray) (w h : Nat) (more : List (Bool × ByteArray) := []) : Part := { id := 1, type, data, properties := ispe w h :: more, method := 1 }

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.6.2.3): images row by row, cut at the right and the lower edge, each as its own properties turn it. Files 080 to 088. -/
def grids_are_joined : Bool :=
  let two (w h rows columns : Nat) (more : List (Bool × ByteArray) := []) := file [made "grid" (grid rows columns w h) w h more, small 2, small 3 [irot 1]] [("dimg", 1, [2, 3])]
  plane (two 16 8 1 2) 0 == List.zipWith (· ++ ·) luma (turned luma) && plane (two 16 8 1 2) 1 == List.zipWith (· ++ ·) blue (turned blue) &&
  plane (two 8 16 2 1) 0 == luma ++ turned luma && plane (two 13 5 1 2) 0 == ((List.zipWith (· ++ ·) luma (turned luma)).take 5).map (·.take 13) && size (two 13 5 1 2) == some (13, 5) &&
  plane (two 16 8 1 2 [irot 1]) 0 == turned (List.zipWith (· ++ ·) luma (turned luma)) &&
  -- The same image twice, and a grid in a grid.
  plane (file [made "grid" (grid 1 2 16 8) 16 8, small 2] [("dimg", 1, [2, 2])]) 0 == luma.map (fun row => row ++ row) &&
  why (two 17 8 1 2) == some (.wrong 1) && why (two 16 8 1 3) == some (.wrong 1) &&
  why (file [made "grid" (grid 1 2 16 8) 16 8, small 2, wide 3] [("dimg", 1, [2, 3])]) == some (.wrong 1) &&
  why (file [made "grid" (join [u8 1, u8 0, u8 0, u8 1, u16 16, u16 8]) 16 8, small 2] [("dimg", 1, [2, 2])]) == some (.unknown 1) &&
  why (file [made "grid" (grid 1 1 8 8) 8 8] [("dimg", 1, [1])]) == some .cycle

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.6.2.3.1): six images in two rows of three, the upper row first and each from the left. -/
def grids_have_rows : Bool :=
  let own (n : Nat) : Image := { width := 2, height := 1, bitDepth := 8, planes := #[{ width := 2, height := 1, samples := #[n.toUInt16, (n + 1).toUInt16] }] }
  let all := #[own 0, own 10, own 20, own 30, own 40, own 50]
  ((Image.grid? 3 2 5 2 all).map fun one => one.planes.toList.map (·.samples.toList)) == some [[0, 1, 10, 11, 20, 30, 31, 40, 41, 50]] && (Image.grid? 3 2 5 2 (all.take 5)).isNone

/-- spec 066 FR5 (ISO/IEC 23000-22, 7.3.6.7, note 2): chroma that has half as many columns has half as many rows after a quarter of a turn, and as many columns after half a turn. -/
def chroma_turns_with_the_image : Bool :=
  let own : Image := { width := 4, height := 2, bitDepth := 8, subX := 1, planes := #[{ width := 4, height := 2, samples := #[0, 1, 2, 3, 4, 5, 6, 7] }, { width := 2, height := 2, samples := #[10, 11, 12, 13] }, { width := 2, height := 2, samples := #[20, 21, 22, 23] }] }
  let lie (l : Laid) := let out := own.laid l; (out.width, out.height, out.subX, out.subY, (out.planes.getD 1 default).samples.toList)
  let whole := Laid.whole 4 2
  lie (whole.turned 1) == (2, 4, 0, 1, [11, 13, 10, 12]) && lie (whole.turned 2) == (4, 2, 1, 0, [13, 12, 11, 10]) && lie (whole.mirrored 0) == (4, 2, 1, 0, [12, 13, 10, 11]) &&
  -- From the second column on no sample of chroma is for two pixels beside each other any more.
  lie (whole.cropped ⟨1, 0, 2, 2⟩) == (2, 2, 0, 0, [10, 11, 12, 13])

/-- spec 066 FR5 (ISO/IEC 23008-12, second amendment, Table 14): where the first sample of chroma is, by the numbers of `pixi`. -/
def chroma_has_a_place : Bool :=
  ((List.range 6).map (Property.samplingOf 2)) == [some ((1, 1), 0, 1/2), some ((1, 1), 1/2, 1/2), some ((1, 1), 0, 0), some ((1, 1), 1/2, 0), some ((1, 1), 0, 1), some ((1, 1), 1/2, 1)] &&
  [(0, 5), (1, 4), (1, 5), (3, 1), (4, 0), (4, 3), (4, 4)].map (fun (type, location) => Property.samplingOf type location) ==
    [some ((0, 0), 0, 0), some ((1, 0), 0, 0), some ((1, 0), 1/2, 0), some ((2, 0), 3/2, 0), some ((0, 1), 0, 1/2), some ((0, 1), 0, 0), some ((0, 1), 0, 1)] &&
  Property.samplingOf 5 0 == none && Property.samplingOf 2 6 == none

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.6.2.1): an image of another one with more properties. File 079. -/
def identities_change_an_image : Bool :=
  plane (file [{ made "iden" .empty 8 8 [irot 1] with method := 0 }, small 2 [imir 0]] [("dimg", 1, [2])]) 0 == turned luma.reverse &&
  why (file [made "iden" .empty 8 8, small 2, small 3] [("dimg", 1, [2, 3])]) == some (.wrong 1) && why (file [made "iden" .empty 8 8, small 2]) == some (.wrong 1)

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.6.2.2): images on a canvas, the first at the bottom, also over its edges, and the color of the canvas where there is none. File 091. -/
def images_lie_on_each_other : Bool :=
  let body (fill : List Nat) (w h : Nat) (places : List (Int × Int)) := join ([u8 0, u8 0] ++ fill.map u16 ++ [u16 w, u16 h] ++ places.map fun (x, y) => s16 x ++ s16 y)
  let two (fill : List Nat) (places : List (Int × Int)) := file [made "iovl" (body fill 12 10 places) 12 10, small 2, small 3 [irot 1]] [("dimg", 1, [2, 3])]
  let black := two [0, 0, 0, 65535] [(-2, 0), (4, 6)]
  let at_ (rows : List (List Nat)) (x y : Nat) : Nat := (rows.getD y []).getD x 1000
  let rows := plane black 0
  -- Linear light, in which the half of sRGB is less: 0.2158 of all, and 55 of 255.
  let gray := two [0x8080, 0x8080, 0x8080, 65535] [(-2, 0), (4, 6)]
  let colored (more : List (Bool × ByteArray)) (fill : List Nat) := file [made "iovl" (body fill 12 10 [(0, 0), (4, 6)]) 12 10 more, small 2, small 3] [("dimg", 1, [2, 3])]
  size black == some (12, 10) && at_ rows 0 0 == at_ luma 2 0 && at_ rows 5 7 == at_ (turned luma) 1 1 && at_ rows 4 5 == at_ luma 6 5 && at_ rows 11 0 == 0 && at_ (plane black 1) 5 0 == 128 &&
  -- White in the colors that no property names: luma 255, no chroma.
  at_ (plane (two [65535, 65535, 65535, 65535] [(-2, 0), (4, 6)]) 0) 11 0 == 255 && at_ (plane (two [65535, 0, 0, 65535] [(-2, 0), (4, 6)]) 0) 11 0 == 76 &&
  why (file [made "iovl" (body [0, 0, 0, 0] 12 10 [(0, 0)]) 12 10, small 2, small 3] [("dimg", 1, [2, 3])]) == some (.wrong 1) &&
  at_ (plane gray 0) 11 0 == 128 && at_ (plane (colored [nclx 1 8 5 true] [0x8080, 0x8080, 0x8080, 65535]) 0) 11 0 == 55 && at_ (plane (colored [nclx 1 13 5 true] [0x8080, 0x8080, 0x8080, 65535]) 0) 11 0 == 128 &&
  -- Red of sRGB by the primaries of P3, where it is no pure red: 0.9175, 0.2003 and 0.1386 (the luma of these is 0.4077). File 433.
  at_ (plane (colored [nclx 12 13 5 true] [65535, 0, 0, 65535]) 0) 11 0 == 104 && at_ (plane (colored [nclx 1 13 5 true] [65535, 0, 0, 65535]) 0) 11 0 == 76

/-- spec 066 FR5 (ISO/IEC 23000-22, 7.3.5.1; ISO/IEC 23008-12, 6.6.2.2.1, 6.9.1): through an image with transparency one sees what lies below it, as much as its samples say, and with each pixel its own chroma. Where the colors are multiplied already
they are not multiplied once more, and what is clear on something clear stays clear. Files 430 and 431. -/
def images_are_seen_through : Bool :=
  let pixel (v a : Nat) (isPremultiplied : Bool := false) : Image × Bool := ({ width := 1, height := 1, bitDepth := 8, planes := #[v, 100, 200].map fun v => { width := 1, height := 1, samples := #[v.toUInt16] }, alpha? := some (8, { width := 1, height := 1, samples := #[a.toUInt16] }) }, isPremultiplied)
  let of (fillAlpha : Nat) (all : List (Image × Bool)) : Option (List Nat × Option Nat) := (Image.overlay? 1 1 (#[0, 128, 128], fillAlpha.toUInt16) (Image.nothingOf 5 true 8) (all.map fun one => (one, 0, 0))).map fun one =>
    (one.planes.toList.map fun p => (p.sample 0 0).toNat, one.alpha?.map fun (_, p) => (p.sample 0 0).toNat)
  -- A third of 200 and two thirds of 50, and chroma by the same shares from its middle on.
  of 255 [pixel 50 255, pixel 200 85] == some ([100, 100, 200], none) && of 255 [pixel 200 51] == some ([40, 122, 142], none) && of 255 [pixel 50 255, pixel 60 51 true] == some ([100, 78, 255], none) &&
  of 255 [pixel 50 255, pixel 200 0] == some ([50, 100, 200], none) && of 255 [pixel 50 51, pixel 200 255] == some ([200, 100, 200], none) &&
  -- On nothing at all it stays as it is, and two halves are three quarters.
  of 0 [pixel 200 51] == some ([200, 100, 200], some 51) && of 0 [] == none && (of 0 [pixel 30 102, pixel 60 102]).map (·.2) == some (some 163) &&
  Image.nothingOf 0 false 10 == #[64, 64, 64] && Image.nothingOf 9 false 8 == #[16, 128, 128] &&
  -- The same by the boxes of a file, where nothing of the upper image is seen and where all of it is.
  (let two (own : Part) := file [made "iovl" (join ([u8 0, u8 0] ++ [0, 0, 0, 65535].map u16 ++ [u16 8, u16 8] ++ List.replicate 4 (s16 0))) 8 8, small 2, small 3 [irot 1], { own with properties := own.properties ++ [auxC alphaName] }] [("dimg", 1, [2, 3]), ("auxl", 4, [3])]
  let rows := plane (two (small 4)) 0
  rows != luma && rows != turned luma && (rows.zipIdx.all fun (row, y) => row.zipIdx.all fun (v, x) => let (a, b) := ((luma.getD y []).getD x 0, ((turned luma).getD y []).getD x 0); min a b ≤ v && v ≤ max a b))

/-! ## Expressions (AVIF 4.2.3) -/

/-- What an expression gives for the samples 100 and 200, as text. -/
def result (bits : Nat) (tokens : List Transform.Token) (samples : List Int := [100, 200]) : Int := ({ bits, tokens } : Transform.Program).at_ fun i => samples.getD i 0

/-- spec 066 FR5 (AVIF 4.2.3.3, Table 2): each operator, with the left operand below the right one on the stack, and every result within the bits of the item. -/
def operators_are_those_of_the_table : Bool :=
  let two (own : Transform.Binary) (a b : Int) (bits : Nat := 16) := result bits [.constant a, .constant b, .binary own]
  let one (own : Transform.Unary) (a : Int) (bits : Nat := 16) := result bits [.constant a, .unary own]
  [one .negation 5, one .absolute (-5), one .not 5, one .not (-1), one .bsr 0, one .bsr (-7), one .bsr 1, one .bsr 9, one .negation (-32768), one .absolute (-128) 8] == [-5, 5, -6, 0, 0, 0, 0, 3, 32767, 127] &&
  [two .sum 3 4, two .difference 3 4, two .product 3 (-4), two .quotient 7 2, two .quotient (-7) 2, two .quotient 7 0, two .and 12 10, two .or 12 10, two .xor 12 10, two .and (-1) 10, two .xor (-1) 0] ==
    [7, -1, -12, 3, -3, 7, 8, 14, 6, 10, -1] &&
  [two .pow 2 10, two .pow 0 0, two .pow 0 (-1), two .pow 2 (-1), two .pow 1 (-5), two .pow (-1) (-3), two .pow (-2) 3, two .pow 3 40, two .pow (-3) 41, two .pow 5 0] == [1024, 0, 0, 0, 1, -1, -8, 32767, -32768, 1] &&
  [two .min 3 4, two .max 3 4, two .sum 30000 30000, two .product (-300) 300, two .sum 100 100 8] == [3, 4, 32767, -32768, 127] &&
  result 16 [.constant 255, .sample 0, .binary .difference] == 155 && result 16 [.sample 0, .sample 1, .binary .sum, .constant 2, .binary .quotient] == 150

/-- spec 066 FR5 (AVIF 4.2.3.2 to 4.2.3.4): expressions that are none, and versions and tokens that are not known. -/
def expressions_are_looked_at : Bool :=
  let is (body : List UInt8) (inputs : Nat) : Option Transform.Wrong := match Transform.read ⟨body.toArray⟩ inputs with
    | .ok _ => none
    | .error why => some why
  [is [1, 3, 0, 0, 255, 1, 129] 1, is [1, 1, 32] 32, is [0x3D, 1, 1] 1] == [none, none, none] &&
  [is [1, 1, 2] 1, is [1, 1, 64] 1, is [1, 2, 1, 129] 1, is [1, 2, 1, 1] 1, is [1, 0] 1, is [1, 2, 1] 1, is [] 1].all (· == some .invalid) &&
  [is [0x41, 1, 1] 1, is [1, 1, 33] 40, is [1, 2, 1, 68] 1, is [1, 3, 1, 1, 138] 1].all (· == some .unknown)

/-- spec 066 FR5 (AVIF 4.2.3 and A.1): the samples of an image by an expression, kept within the bits that `pixi` names. File 095. -/
def images_are_computed : Bool :=
  let made_ (body : List UInt8) (bits : Nat) (inputs : List Part) (more : List (Bool × ByteArray) := []) := file ({ made "sato" ⟨body.toArray⟩ 8 8 (pixi [bits, bits, bits] :: more) with method := 1 } :: inputs) [("dimg", 1, inputs.map (·.id))]
  let negative := made_ [1, 3, 0, 0, 255, 1, 129] 8 [small 2]
  plane negative 0 == luma.map (·.map (255 - ·)) && plane negative 1 == blue.map (·.map (255 - ·)) &&
  -- Two images of 8 bits make one of 16 (A.1): 256 times the first, and the second.
  plane (made_ [2, 5, 0, 0, 0, 1, 0, 1, 130, 2, 128] 16 [small 2, small 3]) 0 == luma.map (·.map (· * 257)) &&
  -- Beyond the largest sample, and with a narrow range beyond the largest one that stands for a color.
  let large (more : List (Bool × ByteArray) := []) := made_ [1, 3, 1, 0, 1, 0, 128] 8 [small 2] more
  plane (large) 0 == luma.map (·.map fun _ => 255) && plane (large [nclx 1 13 6 false]) 0 == luma.map (·.map fun _ => 235) && plane (large [nclx 1 13 6 false]) 1 == blue.map (·.map fun _ => 240) &&
  -- Green, blue and red have the same range.
  [0, 1, 2].all (fun p => (plane (large [nclx 1 13 0 false]) p).all (·.all (· == 235))) &&
  why (made_ [1, 1, 2] 8 [small 2]) == some .invalidFile && why (made_ [0x41, 1, 1] 8 [small 2]) == some (.unknown 1) && why (made_ [1, 3, 1, 2, 128] 8 [small 2, wide 3]) == some (.wrong 1) &&
  -- An image has the channels that it says, all of so many bits. One of transparency is none of the colors. File 429.
  (let own (pixi_ : Bool × ByteArray) := file [{ made "sato" ⟨#[1, 1, 1]⟩ 8 8 [pixi_] with method := 1 }, small 2] [("dimg", 1, [2])]
  let named (all : List Nat) : Bool × ByteArray := (false, full "pixi" 0 1 (join (u8 all.length :: all.map (fun _ => u8 8) ++ all.map fun n => u8 (n * 32))))
  plane (own (pixi [8, 8, 8])) 0 == luma && why (own (pixi [8])) == some (.wrong 1) && why (own (pixi [8, 8])) == some (.wrong 1) && why (own (pixi [8, 8, 8, 8])) == some (.wrong 1) && why (own (pixi [8, 10, 10])) == some (.unknown 1) &&
  why (own (pixi [])) == some (.wrong 1) && plane (own (named [2, 3, 4, 5])) 0 == luma && why (own (named [2, 3, 5])) == some (.wrong 1)) &&
  -- A sample that is larger than the numbers of the stack counts as it is, and what an operator gives is one of these.
  plane (made_ [0, 1, 1] 8 [small 2]) 0 == luma && plane (made_ [0, 3, 1, 0, 0, 128] 8 [small 2]) 0 == luma.map (·.map (min 127)) && result 8 [.sample 1, .constant 127, .binary .and] == 72 && result 8 [.sample 1, .constant (-1), .binary .and] == 127

/-- spec 066 FR5 (AVIF 4.2.3.1; ITU-T H.273, equations 27 to 38): from where to where each plane goes, by the range of the colors and by their matrix. -/
def samples_have_a_range : Bool :=
  let of (matrix : Nat) (isFull : Bool) (bits : Nat) := Transform.ranges { primaries := 1, transfer := 13, «matrix» := matrix, isFull } bits
  of 0 true 8 == [(0, 255), (0, 255), (0, 255)] && of 0 false 8 == [(16, 235), (16, 235), (16, 235)] && [1, 4, 5, 6, 7, 9, 12, 14].all (fun n => of n false 8 == [(16, 235), (16, 240), (16, 240)]) &&
  of 9 false 10 == [(64, 940), (64, 960), (64, 960)] && of 6 false 16 == [(4096, 60160), (4096, 61440), (4096, 61440)] && of 0 false 7 == [(0, 127), (0, 127), (0, 127)] &&
  -- Luma and the two differences of matrix 8 have half of green and quarters, and those of matrix 16 whole steps of 8 bits.
  of 8 false 8 == [(16, 235), (18, 238), (18, 238)] && of 16 false 10 == [(16, 235), (293, 731), (293, 731)]

/-- spec 066 FR5 (AVIF 4.2.3.1; ISO/IEC 23008-12, 6.4.5): an expression runs on the channels of its images. Their transparency is another image, and only a browser's profile computes with it. Files 427 and 428. -/
def transparency_is_not_computed : Bool :=
  let data := file [{ made "sato" ⟨#[1, 3, 0, 0, 255, 1, 129]⟩ 8 8 [pixi [8, 8, 8]] with method := 1 }, small 2, { small 3 with properties := (small 3).properties ++ [auxC alphaName] }] [("dimg", 1, [2]), ("auxl", 3, [2])]
  let of (profile : Profile) : Option (Option (List (List Nat))) := match (open_ data profile >>= (·.choose .still)) with
    | .ok (.item _ own) => some (own.image.alpha?.map fun (_, p) => (List.range 8).map fun y => (List.range 8).map fun x => (p.sample x y).toNat)
    | _ => none
  of .text == some none && of { computesAlpha := true } == some (some (luma.map (·.map (255 - ·))))

/-- spec 066 FR5 (AVIF 9.1, the second table; ISO/IEC 23008-12, 10.2.2.2): properties that say how something is, and change nothing of the image, are known: so an item with one that a reader has to know is read. Each has the size that its class says, and
one that is shorter is none. An image can have several places of a camera. Files 061, 154, 156, 162, 164, 174, 176 and 182. -/
def descriptions_are_known : Bool :=
  let plain : List (String × Nat) := [("mdcv", 24), ("amve", 8), ("cclv", 1)]
  let versioned : List (String × Nat × Nat) := [("rloc", 0, 8), ("reve", 0, 16), ("ndwt", 0, 4), ("cmin", 0, 12), ("cmin", 1, 20), ("cmex", 0, 0), ("cmex", 7, 12), ("cmex", 8, 6), ("cmex", 24, 12), ("cmex", 32, 4)]
  let of (own : ByteArray) : Option Stop := why (file [small 1 [(true, own)]])
  let zeros (n : Nat) : ByteArray := ⟨.replicate n 0⟩
  plain.all (fun (type, size) => of (boxBytes type (zeros size)) == none && of (boxBytes type (zeros (size - 1))) == some (.unknown 1)) &&
  versioned.all (fun (type, flags, size) => of (full type 0 flags (zeros size)) == none && (size = 0 || of (full type 0 flags (zeros (size - 1))) == some (.unknown 1))) && of (full "rloc" 1 0 (zeros 8)) == some (.unknown 1) &&
  why (file [small 1 [(false, full "cmex" 0 0 .empty), (false, full "cmex" 0 32 (zeros 4))]]) == none && why (file [small 1 [(false, full "rloc" 0 0 (zeros 8)), (false, full "rloc" 0 0 (zeros 8))]]) == some (.wrong 1)

/-! ## Transparency, alternatives, colors -/

/-- The samples of the transparency, and whether the colors are multiplied by it. -/
def alpha (data : ByteArray) : Option (List (List Nat) × Bool) := do
  let (_, own) ← (item? data).toOption
  let (_, p) ← own.image.alpha?
  return ((List.range p.height).map fun y => (List.range p.width).map fun x => (p.sample x y).toNat, own.isPremultiplied)

/-- spec 066 FR5 (ISO/IEC 23008-12, 6.4.5, 6.5.8 and 6.9.1): the luma of an auxiliary image that is named so, as its own properties lay it, and made as large as the image. Files 065 to 074. -/
def images_are_transparent : Bool :=
  let with_ (type : String) (other : Part) (prem : Bool := false) := file [small 1, { other with properties := other.properties ++ [auxC type], flags := 1 }] ([("auxl", 2, [1])] ++ if prem then [("prem", 1, [2])] else [])
  alpha (with_ alphaName (small 2)) == some (luma, false) && alpha (with_ "urn:mpeg:hevc:2015:auxid:1" (small 2) true) == some (luma, true) && alpha (with_ "urn:example" (small 2)) == none &&
  alpha (with_ alphaName (small 2 [irot 1])) == some (turned luma, false) &&
  -- Half as many columns: each pixel takes the sample over the middle of it.
  alpha (with_ alphaName (wide 2)) == some (broad.map fun row => (List.range 8).map fun x => row.getD (2 * x + 1) 0, false) && alpha (file [small 1, small 2] [("thmb", 2, [1])]) == none &&
  -- Images side by side keep their transparency, and whether their colors are multiplied by it; a grid where that is so for one of them only can't be shown.
  (let own (prem : List (String × Nat × List Nat)) := file [made "grid" (grid 1 2 16 8) 16 8, small 2, small 3, { small 4 with properties := (small 4).properties ++ [auxC alphaName] }, { small 5 with properties := (small 5).properties ++ [auxC alphaName] }]
    ([("dimg", 1, [2, 3]), ("auxl", 4, [2]), ("auxl", 5, [3])] ++ prem)
  alpha (own []) == some (luma.map (fun row => row ++ row), false) && alpha (own [("prem", 2, [4]), ("prem", 3, [5])]) == some (luma.map (fun row => row ++ row), true) && why (own [("prem", 2, [4])]) == some (.unknown 1))

/-- spec 066 FR5 (ISO/IEC 23000-22, 6.6; ISO/IEC 14496-12, 8.15.3.1): of the alternatives of the primary item the first one that can be read. Files 093, 098 and 099. -/
def alternatives_are_tried : Bool :=
  let item (data : ByteArray) : Option Nat := (shown data).toOption.map (·.1)
  let unknown (id : Nat) : Part := { small id with type := "zzzz" }
  item (file [small 1, small 2] [] [("altr", [2, 1])]) == some 2 && item (file [small 1, unknown 2] [] [("altr", [2, 1])]) == some 1 && item (file [unknown 1, small 2] [] [("altr", [1, 2])]) == some 2 &&
  item (file [small 1, small 2] [] [("ster", [2, 1])]) == some 1 && item (file [small 1, small 2, small 3] [] [("altr", [2, 3])]) == some 1 && item (file [small 1, { small 2 with data := .empty }] [] [("altr", [2, 1])]) == some 1 &&
  why (file [unknown 1, unknown 2] [] [("altr", [1, 2])]) == some (.unknown 2)

/-- spec 066 FR5, FR13 (ISO/IEC 23000-22, 7.3.6.4; ISO/IEC 23008-12, 6.5.5.1): the colors by `colr`, or by the default, also where a number is 2. Those of the bitstream count for nothing. Files 055 to 060. -/
def colors_are_said : Bool :=
  let of (more : List (Bool × ByteArray)) : Option (Space × Nat × Option Bool) := (item? (file [small 1 more])).toOption.map fun (_, own) => let p := own.picture; (p.space, p.matrix, p.isFull)
  let icc : Bool × ByteArray := (false, boxBytes "colr" (u32 (code "prof") ++ ⟨#[1, 2, 3]⟩))
  of [] == some (.codePoints 1 13, 5, some true) && of [nclx 9 16 9 false] == some (.codePoints 9 16, 9, some false) && of [nclx 2 2 2 true] == some (.codePoints 1 13, 5, some true) &&
  -- One of the three alone. Files 435 to 437.
  of [nclx 9 16 2 true] == some (.codePoints 9 16, 5, some true) && of [nclx 2 16 9 true] == some (.codePoints 1 16, 9, some true) && of [nclx 9 2 9 true] == some (.codePoints 9 13, 9, some true) &&
  of [icc] == some (.profile ⟨#[1, 2, 3]⟩, 5, some true) && of [icc, nclx 2 2 1 false] == some (.profile ⟨#[1, 2, 3]⟩, 1, some false) && of [nclx 1 1 1 true, nclx 1 1 1 true] == none

/-- spec 066 FR5, FR13 (ISO/IEC 23000-22, 7.3.6.5; ISO/IEC 23008-12, 6.5.1, 6.5.4.1): how large an image is meant to be when its pixels are no squares. Browsers draw them as squares: file 039. -/
def pixels_have_a_shape : Bool :=
  let of (more : List (Bool × ByteArray)) := (item? (file [wide 1 more])).toOption.map (·.2.picture.display?)
  let pasp (across down : Nat) : Bool × ByteArray := (false, boxBytes "pasp" (u32 across ++ u32 down))
  of [] == some none && of [pasp 5 5] == some none && of [pasp 2 1] == some (some (32, 8)) && of [pasp 1 2] == some (some (16, 16)) && of [pasp 10 11] == some (some (16, 9)) && of [pasp 0 1] == some none &&
  -- It is said of the pixels before they are turned: what is twice as wide lying is twice as high standing.
  of [pasp 2 1, irot 1] == some (some (8, 32)) && of [pasp 2 1, irot 2] == some (some (32, 8)) && of [pasp 1 2, irot 3] == some (some (16, 16)) && of [pasp 2 1, imir 1] == some (some (32, 8))

/-! ## The short form (ISO/IEC 23008-12, second amendment, Annex O) -/

/-- Numbers with their bits, and zeros up to the next byte (O.3.2). -/
def bits (all : List (Nat × Nat)) : ByteArray :=
  let out := all.foldl (init := ({} : Writer)) fun out (width, n) => out.number width n
  (out.number ((8 - out.count) % 8) 0).bytes

/-- A file of the small picture in the short form: its orientation by Exif less 1, whether the picture is its own transparency, and with a gain map and light levels. -/
def short (orientation : Nat) (hasAlpha hasGain : Bool := false) (minor : String := "avif") : ByteArray :=
  let b (is : Bool) : Nat × Nat := (1, if is then 1 else 0)
  let config : ByteArray := ⟨#[0x81, 0, 0x0c, 0]⟩
  let head := bits ([(2, 0), b false, b false, b true, b hasAlpha, b false, b hasGain, b false, b false, b false, (2, 1), (3, orientation), b false, (7, 7), (7, 7), b true, b true, b false] ++
    (if hasAlpha then [b true] else []) ++
    -- The gain map: as large as the image, matrix 6, all values, 4:2:0 in the middle; the other image by its numbers, 9, 16 and 9; light levels for both.
    (if hasGain then [b true, b true, (8, 6), b true, (2, 1), b true, b true, b false, b false, b false, b true, (8, 9), (8, 16), (8, 9), b true, b true] ++ List.replicate 5 (b false) ++ [(16, 1000), (16, 400), b true] ++
      List.replicate 5 (b false) ++ [(16, 4000), (16, 500), b false] else []) ++
    [b false, b false] ++ (if hasGain then [(10, 3), (15, slope.size), (3, 0)] else []) ++ [(3, 4), (15, slope.size - 1)] ++ if hasAlpha then [(15, slope.size), (3, 0)] else [])
  join [boxBytes "ftyp" (u32 (code "mif3") ++ if minor.isEmpty then u32 0 else u32 (code minor)),
    boxBytes "mini" (join ([head, config] ++ (if hasGain then [⟨#[7, 8, 9]⟩] else []) ++ (if hasAlpha then [slope] else []) ++ (if hasGain then [slope] else []) ++ [slope]))]

/-- spec 066 FR5 (O.1, O.3.3, O.4.6): the short form stands for a file with the same image, turned and mirrored by the eight orientations of Exif. Files 120 to 122. -/
def short_files_are_expanded : Bool :=
  let once := turned luma
  [luma, luma.map (·.reverse), turned once, luma.reverse, once.reverse, turned (turned once), once.map (·.reverse), once].zipIdx.all (fun (rows, orientation) => plane (short orientation) 0 == rows) &&
  alpha (short 0 true) == some (luma, true) && alpha (short 7 true) == some (once, true) &&
  ((item? (short 0)).toOption.map fun (_, own) => let p := own.picture; (p.space, p.matrix, p.isFull)) == some (.codePoints 1 13, 6, some true) &&
  why (short 0 (minor := "")) == some .brand && why (short 0 (minor := "heic")) == some .brand

/-- spec 066 FR5 (O.4.3 to O.4.8): what the `MetaBox` has that the short form stands for: items, references, the group and where the data are. An image with a gain map is none that is read here, so the base one is shown. -/
def short_files_have_all_items : Bool := match source (short 5 true true) with
  | .error _ => false
  | .ok s =>
    let own := s.own
    (own.infos.map fun one => (one.id, characters one.type, one.isHidden)) == [(1, "av01", false), (2, "av01", true), (3, "tmap", false), (4, "av01", true)] &&
    (own.references.map fun one => (characters one.type, one.from_, one.to)) == [("auxl", 2, [1]), ("prem", 1, [2]), ("dimg", 3, [1, 4])] && (own.groups.map fun one => (characters one.type, one.id, one.entities)) == [("altr", 5, [3, 1])] &&
    [1, 2, 4].all (fun item => (own.bytes s.around item).toOption == some slope) && (own.bytes s.around 3).toOption == some ⟨#[0, 7, 8, 9]⟩ &&
    s.brands.has "tmap" && s.brands.has "mif1" && s.brands.major == code "avif" &&
    light? (propertiesOf own s.around.file 1) == some (1000, 400) && light? (propertiesOf own s.around.file 3) == some (4000, 500) &&
    nclx? (propertiesOf own s.around.file 3) == some { primaries := 9, transfer := 16, «matrix» := 9, isFull := true } && nclx? (propertiesOf own s.around.file 4) == some { primaries := 2, transfer := 2, «matrix» := 6, isFull := true } &&
    -- The orientation that has the longer side on the other axis.
    extents? (propertiesOf own s.around.file 3) == some (8, 8) && (propertiesOf own s.around.file 1).map (fun one => (characters one.type, one.isEssential)) ==
      [("av1C", true), ("ispe", false), ("pixi", false), ("colr", true), ("clli", false), ("irot", true)] &&
    channels? (propertiesOf own s.around.file 1) == some [{ bits := 8, channel := some 2, subsampling := some (0, 0) }, { bits := 8, channel := some 3, subsampling := some (1, 1), place := some (1/2, 1/2) },
      { bits := 8, channel := some 4, subsampling := some (1, 1), place := some (1/2, 1/2) }] &&
    -- Between four pixels as it is coded, and nowhere that a property could say once it's turned.
    [short 0, short 5].map (fun data => (item? data).toOption.map (·.2.image.chromaPlace?)) == [some (some (1/2, 1/2)), some none] &&
    ((File.choose { brands := s.brands, around := s.around, items := .ok s, movie := none } .still).toOption.map fun | .item id _ => id | .sequence id _ => 100 + id) == some 1

end Heif.ReadTest

open Heif.ReadTest

#guard coded_items_are_decoded
#guard hidden_items_are_not_shown
#guard files_say_what_is_wrong
#guard limits_are_kept
#guard images_are_turned
#guard images_are_cut
#guard grids_are_joined
#guard grids_have_rows
#guard chroma_turns_with_the_image
#guard chroma_has_a_place
#guard identities_change_an_image
#guard images_lie_on_each_other
#guard images_are_seen_through
#guard operators_are_those_of_the_table
#guard expressions_are_looked_at
#guard images_are_computed
#guard samples_have_a_range
#guard transparency_is_not_computed
#guard descriptions_are_known
#guard images_are_transparent
#guard alternatives_are_tried
#guard colors_are_said
#guard pixels_have_a_shape
#guard short_files_are_expanded
#guard short_files_have_all_items
