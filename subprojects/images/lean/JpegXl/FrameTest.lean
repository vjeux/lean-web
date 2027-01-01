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
