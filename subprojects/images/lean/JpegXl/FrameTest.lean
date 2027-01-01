import JpegXl.ShowTest

/-!
# Tests of headers, passes, and frames on each other (ISO/IEC 18181-1, C.2.3, D.3 and F.2)
-/

namespace JpegXl.FrameTest

open GainTest (file frame box)

def image (extra : Array ExtraChannel := #[]) (width : Nat := 1) (height : Nat := 1) : Image := { size := { width, height }, extra }
def one (v : Float) : Plane := .make 1 1 fun _ _ => v

/-- spec 066 FR16: the exponent of a hybrid number can be above that of the alphabet, and the two numbers behind it are left out only where both are the same (C.2.3). -/
def exponents_can_be_above : Bool :=
  let read (log : Nat) (bits : List Nat) := (HeaderTest.of (Hybrid.read log) bits).map fun (own, n) => (own.exponent, own.high, own.low, n)
  read 5 [1, 1, 1, 0, 0, 0, 0, 0, 0] == .ok (7, 0, 0, 9) && read 5 [1, 0, 1] == .ok (5, 0, 0, 3) && read 5 [0, 0, 1, 0, 1, 0, 1, 0] == .ok (4, 2, 1, 8) && read 5 [1, 1, 1, 1, 1, 1] == .ok (7, 7, 0, 6) &&
    read 5 [0, 0, 1, 1, 0, 1] == .error (.wrong "C.2.3")

#guard exponents_can_be_above

/-- spec 066 FR16: by how many halvings the channels are smaller that each pass has (G.4.2). The last one has all that is left, also where the header names it for a smaller size (F.2). -/
def passes_have_their_channels : Bool :=
  let of (count : Nat) (enough : Array (Nat × Nat)) := ({ count, enough } : Passes).ranges
  of 1 #[] == #[(0, 3)] && of 2 #[] == #[(3, 3), (0, 3)] && of 2 #[(4, 1)] == #[(3, 3), (0, 3)] && of 3 #[(8, 0), (2, 1)] == #[(3, 3), (1, 3), (0, 1)] && of 3 #[(4, 0), (1, 1)] == #[(2, 3), (0, 2), (0, 0)]

#guard passes_have_their_channels

/-- A coder that gives 0 again and again, for one context or for more: codes of a single symbol. -/
def zeros (contexts : Nat) : List (Nat × Nat) := [(0, 1)] ++ (if contexts = 1 then [] else [(1, 1), (0, 2)]) ++ [(1, 1), (15, 4), (0, 1)]

/-- A coder whose numbers up to 15 have 4 bits each, the highest one first, and some numbers in it. -/
def nibbles (contexts : Nat) : List (Nat × Nat) :=
  [(0, 1)] ++ (if contexts = 1 then [] else [(1, 1), (0, 2)]) ++ [(1, 1), (15, 4), (1, 1), (3, 4), (7, 3), (0, 2), (0, 2), (0, 2), (0, 2), (2, 2)] ++ .replicate 14 (0, 2)
def said (all : List Nat) : List (Nat × Nat) := all.flatMap fun n => [(n / 8 % 2, 1), (n / 4 % 2, 1), (n / 2 % 2, 1), (n % 2, 1)]

/-- The size of an image up to 512 × 512, and a list of places for sections. -/
def sizeOf_ (width height : Nat) : List (Nat × Nat) := [(0, 1), (0, 2), (height - 1, 9), (0, 3), (0, 2), (width - 1, 9)]
def contents (sections : List ByteArray) : ByteArray := GainTest.packed (GainTest.bits (sections.flatMap fun one => [(0, 2), (one.size, 10)])) ++ sections.foldl (· ++ ·) .empty
def start (head : List (Nat × Nat)) : ByteArray := ⟨#[0xff, 0x0a]⟩ ++ GainTest.packed (GainTest.bits head)

/-- 257 × 1 samples of three colors with 3 bits, the first of which is squeezed. In the last of three groups its second half has no column. The tree gives 7 to the channels behind the second one, and 0 to the others. -/
def squeezedColors : ByteArray :=
  let bits (all : List (Nat × Nat)) : ByteArray := GainTest.packed (GainTest.bits all)
  let global := bits ([(1, 1), (1, 1)] ++ nibbles 6 ++ said [1, 2, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0] ++ zeros 2 ++ [(1, 1), (1, 1), (1, 2), (2, 2), (1, 2), (0, 4), (1, 1), (1, 1), (0, 2), (0, 3), (0, 2)])
  let group := bits [(1, 1), (1, 1), (0, 2)]
  start (sizeOf_ 257 1 ++ [(0, 1), (0, 1), (0, 1), (3, 2), (2, 6), (1, 1), (0, 2), (0, 1), (1, 1), (0, 2), (1, 1)]) ++
    bits [(0, 1), (0, 2), (1, 1), (0, 2), (0, 1), (0, 2), (0, 2), (0, 2), (0, 1), (0, 2), (1, 1), (0, 2), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 1)] ++
    contents [global, .empty, .empty, group, group, group]

/-- 8 × 8 samples of 3 bits with transparency and depth, black and opaque, and a white piece of 4 × 4 that is laid over them at 2, 2 by the only channel of transparency. Whether its number is there is the question. -/
def pieceOver (isSaid : Bool) : ByteArray :=
  let bits (all : List (Nat × Nat)) : ByteArray := GainTest.packed (GainTest.bits all)
  let depth : List (Nat × Nat) := [(0, 1), (3, 2), (2, 6)]
  let rest : List (Nat × Nat) := [(0, 2), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 1)]
  let own : List (Nat × Nat) := [(1, 1), (0, 1), (0, 1), (1, 1), (0, 2)] ++ nibbles 6
  let piece := [1, 1, 0, 0, 3, 3, 0, 2, 2, 4] ++ (if isSaid then [0] else []) ++ [0, 1, 0]
  start (sizeOf_ 8 8 ++ [(0, 1), (0, 1)] ++ depth ++ [(1, 1), (2, 2), (0, 4), (0, 1), (0, 2)] ++ depth ++ [(0, 2), (0, 2), (0, 1), (0, 1), (1, 2)] ++ depth ++ [(0, 2), (0, 2), (0, 1), (1, 1), (0, 2), (1, 1)]) ++
    bits ([(0, 1), (2, 2), (1, 1), (0, 2), (0, 1), (0, 2), (0, 2), (0, 2), (0, 2), (0, 1), (1, 2), (1, 1)] ++ rest) ++ contents [bits (own ++ said [0, 0, 14, 0, 0] ++ zeros 1)] ++
    bits ([(0, 1), (0, 2), (1, 1), (1, 2), (1, 4), (0, 1), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 1), (0, 2), (0, 2), (0, 2), (1, 1)] ++ rest) ++
    contents [bits (nibbles 10 ++ said piece ++ own ++ said [1, 4, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0] ++ zeros 2)]

/-- A matrix of 4 × 4 transforms that is said with a band and two divisors for each channel. -/
def divisors (isBrowser : Bool) : Option (Array Float) :=
  let half (n : Nat) : List (Nat × Nat) := [(n, 16)]
  let all := [(3, 3)] ++ (List.replicate 6 (half 0x3C00)).flatten ++ [(0, 4)] ++ (List.replicate 3 (half 0x3C00)).flatten
  match (Encoding.read 8 3 0 none).on (GainTest.packed (GainTest.bits all)) 0 (isBrowser := isBrowser) with
  | .ok (own, _) => own.params[0]?
  | .error _ => none

/-- spec 066 FR16: four places where browsers do otherwise than the text: how a channel is counted that has nothing in a group (H.2), when a piece says its channel of transparency (K.3.1), what a fourth channel is behind the end of a palette (H.6.4), and two divisors (I.2.4). Chromium,
Firefox and WebKit show the first two files as they are here for browsers. -/
def browsers_read_otherwise : Bool :=
  let at_ (data : ByteArray) (isBrowser : Bool) (x y : Nat) : Option (List Float) := (decode data { isBrowser }).toOption.map fun own => ((own.frames.getD 0 default).planes.map fun p => p.at_ x y).toList
  let table : Channel := { width := 0, height := 4, samples := #[] }
  at_ squeezedColors false 256 0 == some [0, 1, 1] && at_ squeezedColors true 256 0 == some [0, 0, 1] && at_ squeezedColors true 255 0 == some [0, 1, 1] &&
    at_ (pieceOver false) false 3 3 == some [1, 1, 1, 1, 1] && at_ (pieceOver false) false 0 0 == some [0, 0, 0, 1, 1] && (at_ (pieceOver true) false 3 3).isNone &&
    at_ (pieceOver true) true 3 3 == some [1, 1, 1, 1, 1] && (at_ (pieceOver false) true 3 3).isNone &&
    paletteColor table 8 0 3 == 32 && paletteColor table 8 0 3 true == 0 && paletteColor table 8 0 2 true == 32 && divisors false == some #[64, 64] && divisors true == some #[1, 1]

#guard browsers_read_otherwise

/-- spec 066 FR16: the third channel of a group's metadata isn't a part of the image, and the two in front of it have an eighth of the samples of the last one: that decides which ones are beside each other for a tree (H.4.1, G.2.4). A multiplier below 0 is the least one. -/
def metadata_have_their_sizes : Bool :=
  (Blocks.metadataChannels 1 1 1).map (fun one => (one.width, one.height, one.hshift)) == #[(1, 1, 3), (1, 1, 3), (1, 2, 0), (1, 1, 0)] && (Blocks.metadataChannels 9 3 5).map (fun one => (one.width, one.height)) == #[(2, 1), (2, 1), (5, 2), (9, 3)]

#guard metadata_have_their_sizes

/-- spec 066 FR16: frames without time count together, and not the one behind them that has some, nor those that nobody sees (annex M). A tree may have a row more for 16 samples of each channel, of which a gray image has one. A frame of modular samples may say that it takes the low frequencies of another: it has none (Table G.3). -/
def still_frames_count_together : Bool :=
  let one (bits : List (Nat × Nat)) : ByteArray := GainTest.packed (GainTest.bits bits) ++ GainTest.packed (GainTest.bits [(0, 2), (7, 10)]) ++ GainTest.gray
  let rest : List (Nat × Nat) := [(0, 2), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 1)]
  -- An animation; a frame has no time, or ten ticks of a hundredth of a second, or is only there for others.
  let head := start [(1, 1), (0, 5), (0, 3), (0, 5), (0, 1), (1, 1), (0, 3), (0, 1), (0, 1), (1, 1), (0, 2), (0, 2), (0, 2), (0, 1), (0, 1), (0, 2), (1, 1), (0, 2), (0, 1), (1, 1), (1, 1), (0, 2), (1, 1)]
  let shown (ticks : Nat) (isLast : Bool) : ByteArray :=
    one ([(0, 1), (0, 2), (1, 1), (0, 2), (0, 1), (0, 2), (1, 2), (0, 2), (0, 1), (0, 2)] ++ (if ticks = 0 then [(0, 2)] else [(2, 2), (ticks, 8)]) ++ (if isLast then [(1, 1)] else [(0, 1), (0, 2)] ++ if ticks = 0 then [(0, 1)] else []) ++ rest)
  let hidden : ByteArray := one ([(0, 1), (2, 2), (1, 1), (0, 2), (0, 1), (0, 2), (1, 2), (0, 1), (1, 2), (1, 1)] ++ rest)
  let keeps (most : Nat) (all : List ByteArray) : Bool := (decode (all.foldl (· ++ ·) head) { level := { Level.ten with still? := some most } }).toOption.isSome
  let low : ByteArray := start [(1, 1), (0, 5), (0, 3), (0, 5), (0, 1), (0, 1), (0, 1), (0, 2), (1, 1), (0, 2), (0, 1), (1, 1), (0, 2), (1, 1)] ++
    one ([(0, 1), (0, 2), (1, 1), (2, 2), (15, 8), (0, 1), (1, 2), (0, 2), (0, 1), (0, 2), (1, 1)] ++ rest)
  keeps 128 [shown 0 false, shown 0 false, shown 10 true] && !keeps 127 [shown 0 false, shown 0 false, shown 10 true] && keeps 64 [shown 0 false, hidden, shown 10 false, shown 0 true] && !keeps 63 [shown 0 false, shown 10 true] && !keeps 127 [shown 0 false, hidden, shown 0 false, shown 10 true] &&
    mostRows { image (#[{}]) with colors := { space := 1 }, isXyb := false } {} 64 64 == 1024 + 512 && mostRows (image #[{}]) {} 64 64 == 1024 + 1024 && keeps 0 [hidden, shown 10 true] &&
    (decode low).toOption.isSome

#guard still_frames_count_together

/-- spec 066 FR16: an index behind the end of a palette is a color by the bits that the samples of the image have, also where a group of it has a palette of its own (H.6.4). Here 129 × 1 samples lie in two groups of 128, and each has an
empty palette with the index 0 everywhere. -/
def groups_know_the_depth : Bool :=
  let of (depth : List (Nat × Nat)) : Option (List Float) := do
    let global := GainTest.packed (GainTest.bits ([(1, 1), (0, 1), (0, 1), (1, 1), (0, 2)] ++ zeros 6 ++ zeros 1))
    let group := GainTest.packed (GainTest.bits ([(0, 1), (1, 1), (1, 2), (1, 2), (0, 2), (0, 3), (1, 2), (0, 2), (0, 8), (0, 2), (0, 4)] ++ zeros 6 ++ zeros 1))
    let data := ⟨#[0xff, 0x0a]⟩ ++
      GainTest.packed (GainTest.bits ([(0, 1), (0, 2), (0, 9), (0, 3), (0, 2), (128, 9), (0, 1), (0, 1)] ++ depth ++ [(1, 1), (0, 2), (0, 1), (1, 1), (0, 2), (1, 1)])) ++
      GainTest.packed (GainTest.bits [(0, 1), (0, 2), (1, 1), (0, 2), (0, 1), (0, 2), (0, 2), (0, 2), (0, 1), (0, 2), (1, 1), (0, 2), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 1)]) ++
      GainTest.packed (GainTest.bits ([global.size, 0, 0, group.size, group.size].flatMap fun n => [(0, 2), (n, 10)])) ++ global ++ group ++ group
    let own ← (decode data).toOption
    let planes := (← own.frames[0]?).planes
    guard (planes.all fun p => p.width = 129 && p.height = 1)
    return (planes.toList.take 3).flatMap fun p => [p.at_ 0 0, p.at_ 127 0, p.at_ 128 0]
  let is (own : Option (List Float)) (v : Float) : Bool := own.any fun all => all.length = 9 && all.all fun w => (w - v).abs < 1e-12
  is (of [(0, 1), (0, 2)]) (32 / 255) && is (of [(0, 1), (1, 2)]) (128 / 1023) && is (of [(0, 1), (3, 2), (3, 6)]) (2 / 15)

#guard groups_know_the_depth

/-- spec 066 FR16: a color and the transparency that it goes by are mixed by the same frame, also where the channel of transparency itself goes by another one (F.2). -/
def colors_go_by_the_transparency_of_their_frame : Bool :=
  let kept : Kept := { references := #[#[], #[one 1, one 1, one 1, one 1], #[one 0, one 0, one 0, one 0.25], #[]] }
  let of (source : Nat) : List Float :=
    let header : Header := { width := 1, height := 1, blending := { mode := 2, source := 1 }, extraBlending := #[{ mode := 2, source }] }
    (blended (image #[{ kind := .alpha false }]) header kept #[one 0, one 0, one 0, one 0.5]).toList.map (·.at_ 0 0)
  -- Half of 1, which is opaque; and half of a quarter above three quarters.
  of 2 == [0.5, 0.5, 0.5, 0.625] && of 1 == [0.5, 0.5, 0.5, 1]

#guard colors_go_by_the_transparency_of_their_frame

/-- spec 066 FR16: what is kept of a frame that is shown lies as it does in the image, before its colors are changed, too; one that is only there for others is kept as it is (F.2). -/
def frames_are_kept_as_they_lie : Bool :=
  let header : Header := { hasCrop := true, x0 := -1, y0 := -2, width := 4, height := 5, isSavedEarly := true, isLast := false }
  let own : Array Plane := .replicate 3 (.make 4 5 fun x y => Float.ofNat (10 * y + x))
  let of (header : Header) := (recorded (image (width := 2) (height := 2)) header {} own #[one 7]).toList.map fun p => (p.width, p.height, p.samples.toList)
  of header == .replicate 3 (2, 2, [21, 22, 31, 32]) && (of { header with type := .reference }).map (fun (w, h, _) => (w, h)) == .replicate 3 (4, 5) && of { header with isSavedEarly := false } == [(1, 1, [7])]

#guard frames_are_kept_as_they_lie

/-- spec 066 FR16: a channel has an eighth of an eighth of the samples in each direction at least, also in a frame whose header says nothing (F.2). -/
def channels_are_not_too_small : Bool :=
  let read (shift : Nat) (bits : List Nat) := (HeaderTest.of (Header.read (image #[{ shift }])) bits).map (·.2)
  read 6 [1] == .ok 1 && read 7 [1] == .error (.wrong "F.2") && read 8 [1] == .error (.wrong "F.2")

#guard channels_are_not_too_small

/-- spec 066 FR16: the small image in front is turned as the image is (D.3.2), and its frame says times where the image is an animation (Table F.2). -/
def previews_are_as_the_image_says : Bool :=
  let with_ (orientation : Nat) (animation : List (Nat × Nat)) : ByteArray := file 1 1 ([(1, 1), (orientation - 1, 3), (0, 1), (1, 1), (1, 1), (2, 2), (1, 5), (0, 3), (2, 2), (3, 5)] ++ animation)
  let size (data : ByteArray) : Option (Nat × Nat) := (decode data).toOption.bind fun own => own.preview?.bind fun one => one.planes[0]?.map fun p => (p.width, p.height)
  -- 100 ticks a second, and time codes.
  let moving : List (Nat × Nat) := [(1, 1), (0, 2), (0, 2), (0, 2), (1, 1)]
  size (with_ 1 [(0, 1)] ++ frame ++ frame) == some (32, 16) && size (with_ 6 [(0, 1)] ++ frame ++ frame) == some (16, 32) && size (with_ 3 [(0, 1)] ++ frame ++ frame) == some (32, 16) &&
    size (with_ 8 moving ++ frame (time? := some (0, 0)) ++ frame (time? := some (5, 1))) == some (16, 32) && (decode (with_ 1 moving ++ frame ++ frame (time? := some (5, 1)))).toOption.isNone

#guard previews_are_as_the_image_says

/-- spec 066 FR16: an image isn't shown whose channel says that nobody may pass over it who doesn't know it, and one is that has a channel without any such meaning (Table D.9). Both have their samples. -/
def unclear_images_are_not_shown : Bool :=
  let of (type : Nat) : Except Stop File := File.read (signature ++ fileType ++ box "jxlc" (file 1 1 [(0, 1)] (channels := [(1, 2), (0, 1), (2, 2), (type - 2, 4), (0, 1), (0, 2), (0, 2), (0, 2)]) ++ frame (extra := 1)))
  let seen (type : Nat) : Except Stop Nat := do return (← (← of type).seen).1.size
  seen 15 == .error .unclear && seen 16 == .ok 1 && [15, 16].all fun type => (of type >>= (·.decoded)).toOption.any fun (own, _) => own.frames.all (·.planes.size = 4)

#guard unclear_images_are_not_shown

end JpegXl.FrameTest
