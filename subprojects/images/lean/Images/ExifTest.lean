import Images.Exif.Browser.Chromium
import Images.Exif.Browser.Firefox
import Images.Exif.Browser.Webkit
import Images.Jpeg.Exif

/-!
# Exif by the sentences of its text

The files of `spec-data/cipa-dc-008/2024/examples.txt` ask each sentence of a whole picture. Here are the ways up for pictures of any size, and a structure by its parts.
-/

namespace Images.ExifTest

open Images.Exif

/-- A side of what is shown. -/
inductive Side where
  | top
  | bottom
  | left
  | right

/-- Whether a place is on a side of a rectangle with this width and height. -/
def Side.has (side : Side) (width height : Nat) (place : Nat × Nat) : Prop := match side with
  | .top => place.2 = 0
  | .bottom => place.2 + 1 = height
  | .left => place.1 = 0
  | .right => place.1 + 1 = width

/-- On which side the first row of a picture is shown, and on which one its first column, by the number for its way up. [CIPA DC-008: 4.6.5.1.6/2, 11, 12] -/
def sides? : Nat → Option (Side × Side)
  | 1 => some (.top, .left)
  | 2 => some (.top, .right)
  | 3 => some (.bottom, .right)
  | 4 => some (.bottom, .left)
  | 5 => some (.left, .top)
  | 6 => some (.right, .top)
  | 7 => some (.right, .bottom)
  | 8 => some (.left, .bottom)
  | _ => none

/-- spec 066 FR7 (CIPA DC-008, 4.6.5.1.6): a number turns and reverses a picture of any size so that its first row and its first column are on the sides that the text says, and other numbers say nothing. -/
theorem first_rows_and_columns_are_on_their_sides (n : Nat) : match orientation? n, sides? n with
    | some way, some (row, column) => ∀ width height, 0 < width → 0 < height →
        (∀ x < width, row.has (way.size width height).1 (way.size width height).2 (way.shownAt width height x 0)) ∧
        ∀ y < height, column.has (way.size width height).1 (way.size width height).2 (way.shownAt width height 0 y)
    | none, none => True
    | _, _ => False := by
  match n with
  | 0 => trivial
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    intro width height hw hh
    constructor <;> intro i hi <;>
      simp [Side.has, quarter, reversed, Raster.Orientation.size, Raster.Orientation.shownAt] <;> omega
  | n + 9 => simp [orientation?, sides?]

/-- A structure with the higher byte first: the way up 6, 144 and 72 dots for an inch, and in Exif's own directory a size of 12 by 16. -/
def small : ByteArray := ⟨#[
  0x4D, 0x4D, 0, 42, 0, 0, 0, 8,
  0, 5, 1, 0x12, 0, 3, 0, 0, 0, 1, 0, 6, 0, 0, 1, 0x1A, 0, 5, 0, 0, 0, 1, 0, 0, 0, 104, 1, 0x1B, 0, 5, 0, 0, 0, 1, 0, 0, 0, 112, 1, 0x28, 0, 3, 0, 0, 0, 1, 0, 2, 0, 0,
  0x87, 0x69, 0, 4, 0, 0, 0, 1, 0, 0, 0, 74, 0, 0, 0, 0,
  0, 2, 0xA0, 2, 0, 3, 0, 0, 0, 1, 0, 12, 0, 0, 0xA0, 3, 0, 4, 0, 0, 0, 1, 0, 0, 0, 16, 0, 0, 0, 0,
  0, 0, 0, 144, 0, 0, 0, 1, 0, 0, 0, 72, 0, 0, 0, 1]⟩

/-- spec 066 FR7 (CIPA DC-008, 4.6): a structure says what stands in its two directories, and nothing when its header is none. -/
theorem structures_are_read :
    attributes? small = some { orientation? := some { quarters := 1 }, XResolution? := some (144, 1), YResolution? := some (72, 1), ResolutionUnit? := some 2, PixelXDimension? := some 12, PixelYDimension? := some 16 } ∧
    attributes? (small.set! 3 43) = none ∧ attributes? (small.extract 0 8) = some {} ∧
    -- Cut behind its first directory it still says the way up. What is cut off says nothing.
    attributes? (small.extract 0 74) = some { orientation? := some { quarters := 1 }, ResolutionUnit? := some 2 } := by
  decide +kernel

/-- spec 066 FR7 (HTML §4.8.4.3.6): an element has the size that goes with the resolution, turned with the picture, and only one that goes with it exactly. Firefox divides each side of the picture that it shows by the resolution of its
own width and height, and WebKit looks at the way up alone. -/
theorem sizes_go_with_the_resolution :
    let way := { quarters := 1 }
    (attributes? small).map (·.said 24 16) = some { way, size? := some (16, 12) } ∧ (attributes? small).map (·.said 23 16) = some { way } ∧
    Images.Exif.Browser.webkit? small = some way := by
  decide +kernel

/-- spec 066 FR7, FR15: how two browsers take the same structure, in binary32. -/
def browsers_have_their_ways : Bool :=
  let way : Raster.Orientation := { quarters := 1 }
  Images.Exif.Browser.chromium small 24 16 = { way, size? := some (16, 12) } && Images.Exif.Browser.firefox? small 0 24 16 = some { way, size? := some (8, 24) } &&
  -- 23.9 pixels are nearly 12 for 144 dots for an inch, and no size by the text.
  Images.Exif.Browser.chromium small 23 16 = { way, size? := some (16, 12) } && Images.Exif.Browser.chromium small 22 16 = { way }
#guard browsers_have_their_ways

/-- spec 066 FR7 (CIPA DC-008, 4.7.2): of several segments the first one that is Exif's counts. -/
theorem segments_have_a_name :
    let own (way : UInt8) : ByteArray := Images.Jpeg.Exif.name ++ ⟨#[0x49, 0x49, 42, 0, 8, 0, 0, 0, 1, 0, 0x12, 1, 3, 0, 1, 0, 0, 0, way, 0, 0, 0, 0, 0, 0, 0]⟩
    let of (segments : List (Nat × ByteArray)) := (Images.Jpeg.Exif.said segments 3 2).way
    of [(1, own 3), (1, own 6)] = { quarters := 2 } ∧ of [(1, ⟨#[0x68, 0x74, 0x74, 0x70]⟩), (1, own 6)] = { quarters := 1 } ∧ of [(2, own 3)] = {} ∧ of [] = {} := by
  decide +kernel

end Images.ExifTest
