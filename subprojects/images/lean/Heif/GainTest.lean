import Heif.ReadTest

/-!
# Tests of gain maps

The metadata are put together here byte by byte, and the picture of `Codecs.Av1.DecodeTest` is the baseline image and the map. What comes out was calculated by a program of its own, with the formulas of ISO 21496-1 (6.2.1, 6.3) and
the functions of ITU-T H.273 in binary64. Where a browser was asked the same, the comment names the file in `tests/profiles/heif/features.txt`.
-/

namespace Heif.GainTest

open Raster Raster.Real Heif.Gain
open Heif.ReadTest (u8 u16 u32 s32 join file small made nclx pixi irot item?)

deriving instance BEq for Except

/-- A fraction in the metadata: one that can be below 0, and one that cannot. -/
def fraction (n : Int) (d : Nat) : ByteArray := s32 n ++ u32 d

/-- What is said of a component: the least and the greatest logarithm, the power and the two offsets (C.2.2). -/
def channel (all : List (Int × Nat)) : ByteArray := join (all.map fun (n, d) => fraction n d)

/-- The metadata (C.2.2): the first version that can read them, whether the primaries are those of the baseline image, both headrooms and the components. -/
def body (isInBase : Bool) (base alternate : Int × Nat) (channels : List ByteArray) (minimum : Nat := 0) (writer : Nat := minimum) : ByteArray :=
  join ([u16 minimum, u16 writer, u8 ((if channels.length = 1 then 0 else 128) + if isInBase then 64 else 0), fraction base.1 base.2, fraction alternate.1 alternate.2] ++ channels)

def red : ByteArray := channel [(-1, 2), (2, 1), (1, 1), (1, 64), (1, 64)]
def green : ByteArray := channel [(0, 1), (3, 1), (3, 2), (1, 32), (0, 1)]
def blue : ByteArray := channel [(1, 4), (3, 4), (1, 2), (0, 1), (1, 16)]

/-- spec 066 FR13 (ISO 21496-1, C.2): the metadata are numbers with a sign or without one, for one component or three, with what a later edition may have behind them. What they cannot say makes them wrong. -/
def numbers_are_read : Bool :=
  let own : Gain.Channel := { min := -1/2, max := 2, gamma := 1, baseOffset := 1/64, alternateOffset := 1/64 }
  let of (data : ByteArray) : Except Refused Numbers := Numbers.read data 0
  let one (all : List (Int × Nat)) : Except Refused Numbers := of (body false (0, 1) (2, 1) [channel all])
  of (body true (1, 3) (7, 2) [red]) == .ok { isInBase := true, baseHeadroom := 1/3, alternateHeadroom := 7/2, channels := (own, own, own) } &&
  (of (body false (0, 1) (2, 1) [red, green, blue] 0 7 ++ u32 9)).toOption.map (·.channels) ==
    some (own, ({ min := 0, max := 3, gamma := 3/2, baseOffset := 1/32, alternateOffset := 0 } : Gain.Channel), ({ min := 1/4, max := 3/4, gamma := 1/2, baseOffset := 0, alternateOffset := 1/16 } : Gain.Channel)) &&
  -- At another place, and with one byte less.
  (Numbers.read (u8 0 ++ body false (0, 1) (2, 1) [red]) 1).toBool && of ((body false (0, 1) (2, 1) [red]).extract 0 60) == .error .short && of (body false (0, 1) (2, 1) [red, green]) == .error .short &&
  -- A later edition is needed; a denominator of 0; no power; the least number above the greatest; the same headroom for both.
  of (body false (0, 1) (2, 1) [red] 1) == .error .unknown && of (body false (0, 0) (2, 1) [red]) == .error .wrong && of (body false (0, 1) (2, 0) [red]) == .error .wrong && of (body false (2, 1) (4, 2) [red]) == .error .wrong &&
  [[(0, 0), (2, 1), (1, 1), (0, 1), (0, 1)], [(0, 1), (2, 0), (1, 1), (0, 1), (0, 1)], [(0, 1), (2, 1), (1, 0), (0, 1), (0, 1)], [(0, 1), (2, 1), (0, 1), (0, 1), (0, 1)], [(0, 1), (2, 1), (1, 1), (0, 0), (0, 1)],
    [(0, 1), (2, 1), (1, 1), (0, 1), (0, 0)], [(3, 1), (2, 1), (1, 1), (0, 1), (0, 1)]].all (one · == .error .wrong) && (one [(2, 1), (2, 1), (1, 1), (0, 1), (0, 1)]).toBool

/-- spec 066 FR13 (ISO 21496-1, 6.3): between the two headrooms a part of the map counts, below the one nothing and above the other all of it; where the baseline image is the brighter one it counts the other way round. -/
def maps_count_by_the_headroom : Bool :=
  let of (base alternate : Rat) (all : List Rat) : List Rat := all.map fun headroom => ({ (default : Numbers) with baseHeadroom := base, alternateHeadroom := alternate } : Numbers).weight headroom
  of 1 3 [0, 1, 3/2, 2, 3, 9] == [0, 0, 1/4, 1/2, 1, 1] && of 3 1 [9, 3, 5/2, 2, 1, 0] == [0, 0, -1/4, -1/2, -1, -1]

/-- spec 066 FR13 (ISO 21496-1, 6.2.1, 6.3): what a stored value says, and what light it makes, for one component. -/
def light_is_multiplied : Bool :=
  let own : Gain.Channel := { min := -1, max := 3, gamma := 2, baseOffset := 1/64, alternateOffset := 1/32 }
  let near (x : Option Interval) (value : Rat) : Bool := x.any fun one => (one.middle.toRat - value).abs < 1 / 100000000000000
  [((0 : Rat), (-1 : Rat), (0.275342459336639 : Rat)), (1/4, 1, 0.835924428230393), (1, 3, 2.421489674693112)].all fun (stored, logarithm, light) =>
    near (own.unnormalized 64 stored) logarithm && near (do own.apply 64 (3/4) (← own.unnormalized 64 stored) (Real.ofRat 64 (1/2))) light

/-- spec 066 FR13 (ISO 21496-1, 6.2.2): a map with fewer samples or more: a pixel is between the four samples around it, the first one where the first sample is. -/
def maps_have_other_sizes : Bool :=
  let point (n : Int) : Light := (.point n, .point (n + 100), .point 7)
  let map : Table := { width := 2, height := 2, gains := #[point 0, point 8, point 16, point 24] }
  let of (width height : Nat) (places : List (Nat × Nat)) : List (List Rat) := places.map fun (x, y) => let (r, g, b) := map.at_ 64 width height x y; [r, g, b].map (·.middle.toRat)
  (List.range 5).map (between · 5 2) == [(0, 1, 0), (0, 1, 2/5), (0, 1, 4/5), (1, 1, 1/5), (1, 1, 3/5)] && (List.range 2).map (between · 2 5) == [(0, 1, 0), (2, 3, 1/2)] &&
  of 2 2 [(0, 0), (1, 0), (0, 1), (1, 1)] == [[0, 100, 7], [8, 108, 7], [16, 116, 7], [24, 124, 7]] && of 4 4 [(1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (3, 3)] == [[4, 104, 7], [8, 108, 7], [8, 108, 7], [8, 108, 7], [12, 112, 7], [24, 124, 7]] &&
  of 1 1 [(0, 0)] == [[0, 100, 7]]

/-- A file whose alternate image has the item 1, the baseline image 2 and the map 3. The first and the second are alternatives of each other. -/
def mapped (data : ByteArray) (more : List (Bool × ByteArray) := []) (colors : List (Bool × ByteArray) := [nclx 9 16 9 true, pixi [10, 10, 10]]) (version : Nat := 0) (primary : Nat := 2) (inputs : List Nat := [2, 3]) : ByteArray :=
  file [made "tmap" (u8 version ++ data) 8 8 (colors ++ more), small 2 [nclx 1 13 6 true], { small 3 [nclx 2 2 1 true] with flags := 1 }] [("dimg", 1, inputs)] [("altr", [1, 2])] (some primary)

/-- The alternate image, or the one for a display with some headroom: some rows of its three planes. -/
def rows (data : ByteArray) (headroom : Option Rat := none) (all : List Nat := [0, 5]) : Option (List (List Nat)) := do
  let (_, own) ← (item? data).toOption
  let out ← own.applied? (← own.gain?) headroom
  return (List.range 3).map fun p => all.flatMap fun y => (List.range out.image.width).map fun x => (out.image.sample p x y).toNat

/-- spec 066 FR13 (ISO 21496-1, 6 and B.2; ISO/IEC 23008-12, 6.6.2.4): a picture in sRGB with a map of three components becomes one in the colors of BT.2020 and with the function of PQ: with all of the map, with half of it, in the primaries
of either image, and backwards. As files 328, 333 to 336. -/
def maps_are_applied : Bool :=
  let forwards (isInBase : Bool) := mapped (body isInBase (0, 1) (2, 1) [red, green, blue])
  rows (forwards false) == some [[423, 431, 468, 504, 546, 583, 620, 636, 612, 629, 657, 677, 695, 699, 701, 703], [488, 489, 438, 444, 392, 401, 370, 374, 397, 398, 374, 376, 357, 357, 352, 353],
    [511, 511, 494, 494, 477, 476, 467, 467, 475, 475, 466, 466, 461, 461, 460, 460]] &&
  rows (forwards false) (some 1) == some [[390, 396, 426, 457, 491, 522, 552, 566, 546, 560, 583, 599, 614, 617, 619, 621], [497, 498, 450, 460, 411, 425, 397, 403, 423, 427, 405, 409, 392, 393, 388, 389],
    [520, 520, 507, 507, 495, 494, 488, 488, 493, 493, 487, 487, 483, 483, 482, 482]] &&
  rows (forwards true) == some [[421, 429, 471, 507, 556, 593, 635, 651, 623, 640, 673, 692, 714, 717, 721, 723], [496, 496, 453, 457, 421, 426, 411, 412, 423, 425, 412, 413, 406, 406, 405, 405],
    [522, 521, 508, 507, 495, 495, 489, 490, 494, 494, 489, 489, 486, 486, 486, 486]] &&
  rows (mapped (body true (2, 1) (0, 1) [red, green, blue])) == some [[299, 302, 313, 328, 337, 353, 362, 368, 363, 369, 375, 381, 384, 385, 385, 386], [519, 522, 478, 500, 443, 478, 445, 462, 484, 493, 471, 484, 462, 465, 458, 459],
    [539, 539, 535, 534, 532, 530, 529, 529, 530, 529, 528, 527, 527, 527, 527, 527]]

/-- spec 066 FR13: with a map that says the same everywhere a gray picture becomes twice as bright, up to white, or half as bright; and without any headroom it stays as it is. -/
def gray_becomes_brighter : Bool :=
  let of (logarithm : Int) (headroom : Option Rat := none) : Option (List (List Nat)) := do
    let (_, own) ← (item? (mapped (body false (0, 1) (1, 1) [channel [(logarithm, 1), (logarithm, 1), (1, 1), (0, 1), (0, 1)]]) [] [nclx 1 13 6 true])).toOption
    let own := { own with image := { own.image with planes := own.image.planes.extract 0 1 } }
    let out ← own.applied? (← own.gain?) headroom
    return (List.range out.image.planes.size).map fun p => (List.range 8).map fun x => (out.image.sample p x 0).toNat
  let same := List.replicate 8 128
  of 1 == some [[110, 114, 132, 150, 170, 192, 212, 222], same, same] && of (-1) == some [[56, 58, 68, 78, 89, 101, 113, 119], same, same] && of 1 (some 0) == some [[79, 82, 95, 109, 124, 140, 155, 163]]

/-- spec 066 FR13 (ISO/IEC 23008-12, 6.6.2.4.1): one component of a map counts for all three colors, and so do one component's numbers. -/
def one_component_is_for_all : Bool :=
  let picture := (item? (file [small 1])).toOption.map (·.2.image)
  let colors : Nclx := { Nclx.unsaid with «matrix» := 1, isFull := true }
  (do let image ← picture; value? { image with planes := image.planes.extract 0 1 } colors 3 0) == some (109/255, 109/255, 109/255) &&
  -- Values beyond the range are cut off: 16 to 235 is 0 to 1 here.
  (do let image ← picture; value? { image with planes := image.planes.extract 0 1 } { colors with isFull := false } 3 0) == some (93/219, 93/219, 93/219) &&
  (picture.bind (value? · { colors with isFull := false } 7 7)).any (fun (r, g, b) => 0 ≤ b && b < g && g < 1 && 0 < r && r < 1) && picture.bind (value? · { colors with «matrix» := 3 } 0 0) == none

/-- spec 066 FR13 (ISO 21496-1, C.2.3 and 5.3.3; ISO/IEC 23008-12, 6.6.2.4.3): a map that cannot be used leaves the baseline image, and an item that is no such item is passed over. Files 345 to 357. -/
def maps_that_say_nothing : Bool :=
  let good := body false (0, 1) (2, 1) [red]
  let of (data : ByteArray) : Option (Nat × Bool) := (item? data).toOption.map fun (id, own) => (id, own.gain?.isSome)
  of (mapped good) == some (1, true) && of (mapped (body false (0, 1) (2, 1) [red] 1)) == some (1, false) && of (mapped (body false (0, 1) (0, 1) [red])) == some (1, false) &&
  -- Metadata that are cut off, another version, one input and three.
  of (mapped (good.extract 0 60)) == some (2, false) && of (mapped good [] [] 1) == some (2, false) && of (mapped good (inputs := [2])) == some (2, false) && of (mapped good (inputs := [2, 3, 3])) == some (2, false) &&
  -- Without colors of its own it has those of the baseline image, and as many bits.
  ((item? (mapped good [] [])).toOption.bind (·.2.gain?)).map (fun own => (own.colors.primaries, own.colors.transfer, own.bits)) == some (1, 13, 8) &&
  ((item? (mapped good)).toOption.bind (·.2.gain?)).map (fun own => (own.colors.primaries, own.colors.transfer, own.bits)) == some (9, 16, 10)

/-- spec 066 FR13 (ISO/IEC 23008-12, 6.6.2.4.1): for an item that is made of it, the map has been applied in whole; and a map lies as its picture was coded, however that is turned later. File 368. -/
def maps_go_with_their_picture : Bool :=
  let data := body false (0, 1) (2, 1) [red, green, blue]
  let straight := rows (mapped data) none (List.range 8)
  let turned := rows (mapped data [irot 2]) none (List.range 8)
  let around := file [{ made "iden" .empty 8 8 with id := 4 }, made "tmap" (u8 0 ++ data) 8 8 [nclx 9 16 9 true, pixi [10, 10, 10]], small 2 [nclx 1 13 6 true], small 3 [nclx 2 2 1 true]] [("dimg", 4, [1]), ("dimg", 1, [2, 3])] [] (some 4)
  let other := (item? around).toOption.map fun (id, own) => (id, own.gain?.isSome, (List.range 3).map fun p => (List.range 64).map fun i => (own.image.sample p (i % 8) (i / 8)).toNat)
  straight.isSome && turned == straight.map (·.map List.reverse) && other == straight.map fun all => (4, false, all)

end Heif.GainTest

open Heif.GainTest

#guard numbers_are_read
#guard maps_count_by_the_headroom
#guard light_is_multiplied
#guard maps_have_other_sizes
#guard maps_are_applied
#guard gray_becomes_brighter
#guard one_component_is_for_all
#guard maps_that_say_nothing
#guard maps_go_with_their_picture
