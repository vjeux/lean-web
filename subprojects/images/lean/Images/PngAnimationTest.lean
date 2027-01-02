import Images.Png.Conform
import Images.Png.Encode
import Images.PngFilesTest

/-!
# Animations of PNG, and which files conform
-/

namespace Images.PngAnimationTest

open Raster Images.Png Images.Gen.Png Images.PngFilesTest

/-! ## Animations (§4.9, §11.3.6) -/

/-- An animation of two pixels, gray with alpha. The image is its first frame, and each other frame has one pixel. -/
def animation : List ChunkData :=
  let control (n width x delay den dispose blend : Nat) : ChunkData := .fcTL ⟨n, width, 1, x, 0, delay, den, dispose, blend⟩
  let frame (n : Nat) (pixel : List UInt8) : ChunkData := .fdAT ⟨n, store ⟨(0 :: pixel).toArray⟩⟩
  [.IHDR ⟨2, 1, 8, 4, 0, 0, 0⟩, .acTL ⟨4, 0⟩,
    control 0 2 0 1 2 0 0, .IDAT ⟨store ⟨#[0, 10, 255, 20, 255]⟩⟩,
    control 1 1 1 3 0 1 1, frame 2 [200, 128],
    control 3 1 0 0 1 2 0, frame 4 [0, 0],
    control 5 1 1 1 1 0 1, frame 6 [50, 255], .IEND {}]

/-- What each frame of an animation shows and for how long, how often it plays, and what is wrong. -/
structure Played where
  frames : List (List (Nat × Nat) × Rat)
  plays : Option Nat := none
  problem : Option AnimationProblem := none
deriving DecidableEq

/-- That of an animation when these chunks were read. -/
def played (data : List ChunkData) (stopped : Stopped := .atEnd) (limits : Limits := {}) : Option Played :=
  let r : Reading := { known := some { header := ⟨2, 1, 8, 4, 0, 0, 0⟩ }, chunks := data.toArray }
  (r.animation? stopped limits).map fun a => ⟨(a.play 2 1).map fun (buffer, delay) => (buffer.pixels.toList.map fun p => (p.red, p.alpha), delay), a.plays, a.problem⟩

/-- What the first frame of `animation` shows. -/
def first : List (Nat × Nat) × Rat := ([(10, 255), (20, 255)], 1 / 2)

/-- spec 066 FR1, FR12: frames are drawn over what is there or in its place, and what one leaves is as it says: all of it, nothing in its region, or what was there before. A delay without a
denominator is in hundredths of a second. -/
theorem frames_are_drawn_and_disposed_of :
    played animation = some { frames := [first, ([(10, 255), (110, 255)], 3 / 100), ([(0, 0), (0, 0)], 0), ([(10, 255), (50, 255)], 1)] } := by
  decide +kernel

/-- The first thing that is wrong with an animation. -/
def problem (data : List ChunkData) : Option (Option AnimationProblem) := (played data).map (·.problem)

/-- spec 066 FR1, FR9, FR12: the first thing that is wrong with an animation is named: a sequence number, the number of frames, a frame without data, and data without a frame. -/
theorem problems_of_animations_are_named :
    problem (animation.eraseIdx 4) = some (some (.sequence 1 2)) ∧ problem (animation.set 1 (.acTL ⟨5, 1⟩)) = some (some (.frameCount 5 4)) ∧
    problem ((animation.set 1 (.acTL ⟨2, 1⟩)).take 5 ++ [.IEND {}]) = some (some (.noData 1)) ∧
    problem [.IHDR ⟨2, 1, 8, 4, 0, 0, 0⟩, .acTL ⟨1, 0⟩, .IDAT ⟨store ⟨#[0, 10, 255, 20, 255]⟩⟩, .fdAT ⟨0, .empty⟩, .IEND {}] = some (some .noControl) ∧
    problem (animation.set 2 (.fcTL ⟨0, 1, 1, 1, 0, 1, 1, 0, 0⟩)) = some (some .defaultImage) ∧ played (animation.eraseIdx 1) = none := by
  decide +kernel

/-- spec 066 FR1, FR8, FR9, FR12: an animation ends before the first frame whose image data are damaged. Bytes behind the data are passed over, and data that can still come are no mistake: the frame is
not there yet. -/
theorem animations_end_at_a_damaged_frame :
    let second (data : ByteArray) := animation.set 5 (.fdAT ⟨2, data⟩)
    let good := store ⟨#[0, 200, 128]⟩
    played (second (store ⟨#[7, 200, 128]⟩)) = some ⟨[first], none, some (.data 1 (.filterType 7))⟩ ∧ played (second (good.push 0)) = played animation ∧
    played (second (good.extract 0 8)) = some ⟨[first], none, some (.data 1 .needsInput)⟩ ∧
    played ((second (good.extract 0 8)).take 6) .needsInput = some { frames := [first] } ∧ played (animation.take 5) .needsInput = some { frames := [first] } := by
  decide +kernel

/-- spec 066 FR1, FR9, FR12: an index that the palette has no color for ends no animation: the frame has opaque black there, and the ones behind it play. No such file conforms. -/
theorem animations_go_on_behind_an_index_without_a_color :
    let control (n : Nat) : ChunkData := .fcTL ⟨n, 2, 1, 0, 0, 1, 1, 0, 0⟩
    let line (a b : UInt8) := store ⟨#[0, a, b]⟩
    let r : Reading := { known := some { header := ⟨2, 1, 8, 3, 0, 0, 0⟩, colors := 2 }, chunks := #[.IHDR ⟨2, 1, 8, 3, 0, 0, 0⟩, .PLTE ⟨#[⟨255, 0, 0⟩, ⟨0, 255, 0⟩]⟩, .acTL ⟨3, 0⟩,
      control 0, .IDAT ⟨line 0 1⟩, control 1, .fdAT ⟨2, line 1 200⟩, control 3, .fdAT ⟨4, line 1 0⟩, .IEND {}] }
    (r.animation? .atEnd).map (fun a => ((a.play 2 1).map fun (buffer, _) => buffer.pixels.toList.map fun p => (p.red, p.green, p.alpha), a.problem)) =
      some ([[(255, 0, 255), (0, 255, 255)], [(0, 255, 255), (0, 0, 255)], [(0, 255, 255), (255, 0, 255)]], none) := by
  decide +kernel

/-- spec 066 FR1, FR9, FR12: where all browsers go on, an animation does (`DIFFERENCES.md`): behind a frame whose data have a row too few, and it shows the others; behind one with a row too many;
and behind one with another check value. -/
theorem animations_go_on_behind_wrong_data :
    let control (n : Nat) : ChunkData := .fcTL ⟨n, 1, 2, 0, 0, 1, 1, 0, 0⟩
    let rows (v : UInt8) : ByteArray := ⟨#[0, v, 0, v + 50]⟩
    let wrongSum (data : ByteArray) := let d := store data; d.set! (d.size - 1) (d[d.size - 1]! + 1)
    let r : Reading := { known := some { header := ⟨1, 2, 8, 0, 0, 0, 0⟩ }, chunks := #[.IHDR ⟨1, 2, 8, 0, 0, 0, 0⟩, .acTL ⟨5, 0⟩, control 0, .IDAT ⟨store (rows 10)⟩,
      control 1, .fdAT ⟨2, store ⟨#[0, 60]⟩⟩, control 3, .fdAT ⟨4, store (rows 20 ++ ⟨#[0, 1]⟩)⟩, control 5, .fdAT ⟨6, wrongSum (rows 30)⟩, control 7, .fdAT ⟨8, store (rows 40)⟩, .IEND {}] }
    (r.animation? .atEnd).map (fun a => ((a.play 1 2).map fun (buffer, _) => buffer.pixels.toList.map (·.red), a.problem)) =
      some ([[10, 60], [60, 60], [20, 70], [30, 80], [40, 90]], none) := by
  decide +kernel

/-- An animation of two frames of one gray pixel over another, behind an image that is none of them, with these data. -/
def twoFrames (first second : ByteArray) : Option Played :=
  let control (n : Nat) : ChunkData := .fcTL ⟨n, 1, 2, 0, 0, 1, 1, 0, 0⟩
  let r : Reading := { known := some { header := ⟨1, 2, 8, 0, 0, 0, 0⟩ }, chunks := #[.acTL ⟨2, 0⟩, .IDAT ⟨store ⟨#[0, 1, 0, 2]⟩⟩, control 0, .fdAT ⟨1, first⟩, control 2, .fdAT ⟨3, second⟩, .IEND {}] }
  (r.animation? .atEnd).map fun a => ⟨(a.play 1 2).map fun (buffer, delay) => (buffer.pixels.toList.map fun p => (p.red, p.alpha), delay), a.plays, a.problem⟩

/-- spec 066 FR1, FR9, FR12: and a first frame is shown that can't be decompressed, with what there is of it, where a later one ends the animation. Where the data only end, the static image is shown, as
the text says. -/
theorem first_frames_are_shown_when_they_are_damaged :
    -- A block that stores one row, and one of a type that there is none of.
    let damaged : ByteArray := ⟨#[0x78, 0x01, 0, 2, 0, 0xFD, 0xFF, 0, 60, 7]⟩
    let good := store ⟨#[0, 30, 0, 40]⟩
    twoFrames damaged good = some { frames := [([(60, 255), (0, 0)], 1)], problem := some (.data 0 (.compressed (.deflate .reservedBlockType))) } ∧
    twoFrames good damaged = some { frames := [([(30, 255), (40, 255)], 1)], problem := some (.data 1 (.compressed (.deflate .reservedBlockType))) } ∧
    twoFrames (good.extract 0 9) good = some { frames := [], problem := some (.data 0 .needsInput) } := by
  decide +kernel

/-- spec 066 FR1, FR9, FR12: of two controls in front of the image data the last one counts, and both take their numbers, as in all browsers (`DIFFERENCES.md`): the first frame is there for 3 seconds. -/
theorem the_last_control_in_front_of_the_image_counts :
    let control (n seconds : Nat) : ChunkData := .fcTL ⟨n, 1, 1, 0, 0, seconds, 1, 0, 0⟩
    let file := fileOf (chunksOf [.IHDR ⟨1, 1, 8, 0, 0, 0, 0⟩, .acTL ⟨2, 0⟩, control 0 1, control 1 3, .IDAT ⟨store ⟨#[0, 10]⟩⟩, control 2 1, .fdAT ⟨3, store ⟨#[0, 60]⟩⟩, .IEND {}] 0)
    let r := read file
    r.1.problems.toList = [.misplaced 3 .fcTL] ∧
    (r.1.animation? r.2).map (fun a => ((a.play 1 1).map fun (buffer, delay) => (buffer.pixels.toList.map (·.red), delay), a.problem)) = some ([([10], 3), ([60], 1)], none) := by
  decide +kernel

/-- spec 066 FR9, FR12: a frame more than there shall be is none, and with a limit there is no animation that has more. -/
theorem animations_have_their_number_of_frames :
    played (animation.set 1 (.acTL ⟨1, 0⟩)) = some ⟨[first], none, some (.frameCount 1 4)⟩ ∧ played animation .atEnd { frames := some 3 } = none ∧
    (played animation .atEnd { frames := some 4, side := some 2, pixels := some 2 }).isSome = true := by
  decide +kernel

/-- spec 066 FR14: an encoder writes the chunks of an animation where they belong. The image is its first frame when that has no data of its own, and otherwise all frames stand behind the
image. -/
theorem animations_are_written :
    let image : Image := { header := ⟨2, 1, .greyscaleWithAlpha, 8, false⟩, scanlines := ⟨#[10, 255, 20, 255]⟩ }
    let isOther : ChunkData → Bool | .IHDR _ | .IDAT _ | .IEND _ => false | _ => true
    let written (others : List ChunkData) := (image.chunks { compress := store, filters := fun _ _ _ => .none } others).map fun chunk => (chunk.chunkType, chunk.chunkData)
    written (animation.filter isOther) = (chunksOf animation 4).map (fun chunk => (chunk.chunkType, chunk.chunkData)) ∧
    (written [.acTL ⟨1, 0⟩, .fcTL ⟨0, 2, 1, 0, 0, 1, 1, 0, 0⟩, .fdAT ⟨1, .empty⟩]).map (ChunkType.of? ·.1) =
      [some .IHDR, some .acTL, some .IDAT, some .fcTL, some .fdAT, some .IEND] := by
  decide +kernel

/-! ## Conformance (§15.3) -/

/-- Whether a file conforms, and whether a decoder takes it. -/
def judged (file : ByteArray) : Bool × Bool := (conforms file, accepts file)

/-- The same for the file with these data. -/
def check (data : List ChunkData) (colorType : Nat := 3) : Bool × Bool := judged (fileOf (chunksOf data colorType))

/-- spec 066 FR1, FR9: which files conform, and that a decoder takes these: an image, and one with a chunk that nobody knows. Without an end it is none, and neither with a filter type that there
is not. -/
theorem files_conform_or_not :
    check data = (true, true) ∧ judged (fileOf (chunks.take 3 ++ [chunkOf "teST".toUTF8 .empty] ++ chunks.drop 3)) = (true, true) ∧
    check (data.eraseIdx 4) = (false, false) ∧ check (data.set 3 (.IDAT ⟨store ⟨#[7, 0x40]⟩⟩)) = (false, false) := by
  decide +kernel

-- spec 066 FR1, FR9: so do an image with two chunks that say what its colors are, and an animation, also when bytes stand behind the image data of a frame, as they may behind those of the image.
#guard check (data.take 1 ++ [.cICP ⟨12, 13, 0, 1⟩, .iCCP ⟨"p".toUTF8, 0, .empty⟩] ++ data.drop 1) = (true, true)
#guard check animation 4 = (true, true) && check (animation.set 5 (.fdAT ⟨2, (store ⟨#[0, 200, 128]⟩).push 0⟩)) 4 = (true, true)
-- An image without its palette is none, and neither is one with a value that the text does not have. A decoder shows the image of an animation that lacks the data of a frame.
#guard check (data.eraseIdx 1) = (false, false) && check (data.take 1 ++ [.sRGB ⟨4⟩] ++ data.drop 1) = (false, false) && check (animation.eraseIdx 5) 4 = (false, true)

end Images.PngAnimationTest
