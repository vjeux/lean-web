import Pdf.Gen.Rendering
import Pdf.Graphics.Color
import Raster.Color.Icc.Transform

/-!
# Colors on a device (ISO 32000-2, 10.2 to 10.5)

What shows a page has a space of its own: gray, red with green and blue, or four inks (10.2). A color of another space becomes one of that
(0xea1f169f). Between the spaces of a device the text has formulas, and a color of CIE goes through profiles (10.3.1, 0x635f12c2), which are
data of the device.
-/

namespace Pdf

/-! ## From one space of a device to another (10.4.2) -/

/-- 10.4.2.2: 0x37538e97, 0x6f43d926, 0x846266e1. -/
def rgbOfGray (gray : Rat) : List Rat := [gray, gray, gray]

/-- 10.4.2.2, 0x1f6fef8c. -/
def grayOfRgb (r g b : Rat) : Rat := 3 / 10 * r + 59 / 100 * g + 11 / 100 * b

/-- 10.4.2.3, 0x84b7c648. -/
def cmykOfGray (gray : Rat) : List Rat := [0, 0, 0, 1 - gray]

/-- 10.4.2.3, 0x8913c2f5. -/
def grayOfCmyk (c m y k : Rat) : Rat := 1 - min 1 (3 / 10 * c + 59 / 100 * m + 11 / 100 * y + k)

/-- 10.4.2.5, 0x252ff884. -/
def rgbOfCmyk (c m y k : Rat) : List Rat := [1 - min 1 (c + k), 1 - min 1 (m + k), 1 - min 1 (y + k)]

/-- What a function makes of a number, or why it makes nothing of it. -/
abbrev Tone := Rat → Except FunctionFailure Rat

/-- The function that an object is for a parameter with one input and one output (10.4.2.4: 0xed77d08b, 0xfa9e928f, 0x6c6eecd6; 10.5:
0x18a98f25, 0xd8c94836; table 142, 0x2885d1fe). -/
def Function.single (function : Function) : Tone := fun x => do
  match ← function.values [x] with
  | [y] => return y
  | _ => throw .results

/-- 10.4.2.4: 0x09474c8b, 0xc3d1748d, 0x4ae754d1. Both functions get the least of the three inks (0xd60477df): one says how much black there
is to be (0x317b78da; table 52, 0xd457c170), the other how much less of each of the three (0xd4bfc3aa; table 52, 0x14c91e4e). A result
outside of 0 to 1 becomes the nearest (0x36c2c5bd, 0x9cf530e4). -/
def cmykOfRgb (blackGeneration undercolorRemoval : Tone) (r g b : Rat) : Except FunctionFailure (List Rat) := do
  let (c, m, y) := (1 - r, 1 - g, 1 - b)
  let k := min c (min m y)
  let part (x : Rat) := min 1 (max 0 x)
  let (black, less) := (← blackGeneration k, ← undercolorRemoval k)
  return [part (c - less), part (m - less), part (y - less), part black]

/-- spec 070 FR13: a gray that becomes one of the other two spaces of devices comes back as it was. -/
theorem gray_there_and_back (gray : Rat) (h : 0 ≤ gray) :
    grayOfRgb gray gray gray = gray ∧ grayOfCmyk 0 0 0 (1 - gray) = gray ∧ rgbOfCmyk 0 0 0 (1 - gray) = [gray, gray, gray] := by
  have : min (1 : Rat) (1 - gray) = 1 - gray := by grind
  refine ⟨by unfold grayOfRgb; grind, ?_, ?_⟩
  · have e : 3 / 10 * (0 : Rat) + 59 / 100 * 0 + 11 / 100 * 0 + (1 - gray) = 1 - gray := by grind
    unfold grayOfCmyk
    rw [e, this]
    grind
  · have e : (0 : Rat) + (1 - gray) = 1 - gray := by grind
    unfold rgbOfCmyk
    rw [e, this]
    have : 1 - (1 - gray) = gray := by grind
    rw [this]

/-! ## Transfer functions (10.5) -/

/-- What the device gets for a component: the function takes and gives light, not ink (0xad6b1964, 0x149233c5, 0x269ac0d4), each component
by itself (0x1109b114) and in the space of the device (0xfff519e4, 0x9221354b, 0xe9c3cb8d; table 52, 0xff7d0a71). It comes after all
conversions (0x08d96218). What comes out is light. -/
def transferred (transfer : Tone) (isInk : Bool) (x : Rat) : Except FunctionFailure Rat :=
  (transfer (if isInk then 1 - x else x)).map ColorSpace.unit.clip

/-- The functions of the graphics state: one that holds for every component (0x050addaa), or four, which are those of a screen's three
lights with the gray behind them, or those of the four inks (0x74257d6e; table 57, 0x1c28def5). A device with three components takes the
first three of them, and one with gray the last (0xcbe2c0f6). An ink that the device has beside those of its space gets none of them: only a halftone
can have one for it (0x95624ef1). -/
def transferFor (functions : List Tone) (components place : Nat) : Tone :=
  match functions with
  | [one] => if place < components then one else Except.ok
  | [r, g, b, gray] => if components = 1 then gray else ([r, g, b, gray][place]?).getD Except.ok
  | _ => Except.ok

/-! ## A device -/

/-- What shows a page: its own space, and what it knows of the spaces of CIE (8.6.4.1, 0x1f69a6fd; 10.3.2: 0x2aef68bf, 0x3c7cb507; 10.4.2.1,
0x8582b1fd). -/
structure Device where
  /-- `gray`, `rgb` or `cmyk` (10.2). -/
  space : ColorSpace
  /-- The color of a space for the light of another color, with the white and the black that the space of that has (8.6.5.3: 0xbc898fbf,
  0xd5bbbbd9), and with how it is to come out. The space is one of the device, or one of CIE in which colors are mixed: a profile leads both
  ways then. -/
  ofLight : (target : ColorSpace) → (white black : Xyz) → Intent → (blackPoint : Option Bool) → Xyz → Except FunctionFailure (List Rat)
  /-- The light of a color by a profile: only the part of it that leads to CIE counts, and the intent that it has says nothing (8.6.5.5:
  0xf0742381, 0xcdfeaaec, 0xf2d2a8bf). There is none for a profile that nobody understands. -/
  ofProfile? : (profile : ByteArray) → Intent → List Rat → Option (Xyz × Xyz × Xyz)
  /-- What stands for the functions of black where a page has none (10.4.2.4, 0x56b4b9b1; table 52, 0xc782ba58). -/
  blackGeneration : Tone := Except.ok
  undercolorRemoval : Tone := Except.ok
  /-- The device can leave inks as they are (8.6.7). -/
  supportsOverprint : Bool := false
  /-- It is a screen that shows a page as the viewers of both browsers do wherever these agree, also against the text (`DIFFERENCES.md`). For any
  other device the text counts alone. -/
  isScreen : Bool := false
  /-- Inks with names that it has beside those of its own space (10.2, 0x824c84c9). A screen has none. -/
  inks : List String := []

/-- What of the graphics state counts when a color is converted (11.7.5.3: 0x29e4c09e, 0x5ce24210, 0x414a628c, 0xcb6cbe7c). -/
structure ConversionState where
  intent : Intent := .relative
  blackPoint : Option Bool := none
  blackGeneration : Option Tone := none
  undercolorRemoval : Option Tone := none

namespace Device

/-- The names by which a halftone has the components of a device (10.6.5.6: 0x6d8d71f9, 0x64d027e2). -/
def components (device : Device) : List String :=
  (match device.space.size with
    | 1 => ["Gray"]
    | 3 => ["Red", "Green", "Blue"]
    | _ => ["Cyan", "Magenta", "Yellow", "Black"]) ++ device.inks

/-- A color of one space of a device in another one of them. -/
def between (device : Device) (state : ConversionState) (target : ColorSpace) (space : ColorSpace) (color : List Rat)
    : Except FunctionFailure (List Rat) :=
  match space, target, color with
  | .gray, .rgb, [gray] => .ok (rgbOfGray gray)
  | .gray, .cmyk, [gray] => .ok (cmykOfGray gray)
  | .rgb, .gray, [r, g, b] => .ok [grayOfRgb r g b]
  | .rgb, .cmyk, [r, g, b] =>
    cmykOfRgb (state.blackGeneration.getD device.blackGeneration) (state.undercolorRemoval.getD device.undercolorRemoval) r g b
  | .cmyk, .gray, [c, m, y, k] => .ok [grayOfCmyk c m y k]
  | .cmyk, .rgb, [c, m, y, k] => .ok (rgbOfCmyk c m y k)
  | _, _, color => .ok color

/-- A color of any space in another one: that of the device, or one in which colors are mixed. A special space gives one of the space below
it first, and a profile that nobody understands is as good as the space that stands for it (8.6.5.5, 0x9f60d668; table 65: 0x0c467dea,
0xc5fe87e5). Between two spaces that are the same nothing is done (8.6.5.7, 0x1268296d). -/
def convert (device : Device) (state : ConversionState) (target space : ColorSpace) (color : List Rat) : Except FunctionFailure
    (List Rat) := do
  let (space, color) ← space.resolved color
  let light (white black light : Xyz) := device.ofLight target white black state.intent state.blackPoint light
  match space with
  | .icc profile alternate _ => match device.ofProfile? profile state.intent color with
    | some (white, black, xyz) => light white black xyz
    | none =>
      let (space, color) := (alternate, alternate.nearest color)
      match space, ← space.light? color with
      | .calGray white black _, some xyz | .calRgb white black .., some xyz | .lab white black .., some xyz => light white black xyz
      | _, _ => device.between state target space color
  | .calGray white black _ | .calRgb white black .. | .lab white black .. => match ← space.light? color with
    | some xyz => light white black xyz
    | none => return color
  | _ => device.between state target space color

/-- How bright a color is (11.5.3): the `Y` of its light in a space of CIE, and the gray that it becomes in one of a device. -/
def brightness (device : Device) (space : ColorSpace) (color : List Rat) : Except FunctionFailure Rat := do
  let (space, color) ← space.resolved color
  match ← space.light? color with
  | some xyz => return xyz.y
  | none => match space with
    | .icc profile alternate _ => match device.ofProfile? profile .relative color with
      | some (_, _, xyz) => return xyz.y
      | none =>
        let (space, color) := (alternate, alternate.nearest color)
        match ← space.light? color with
        | some xyz => return xyz.y
        | none => return (← device.between {} .gray space color).headD 0
    | space => return (← device.between {} .gray space color).headD 0

end Device

/-- The components of a gray, red with green and blue, or four inks: the only spaces in which colors can be mixed (11.3.4: 0xfc764a45,
0x54cb26bf, 0x4f7c6eb9; table 145: 0x33be61ee, 0xcf0e4c5c, 0xd9ddce17; 8.6.5.5: 0x42f553a9, 0x4d5ef43b). -/
def ColorSpace.canBlend : ColorSpace → Bool
  | .gray | .rgb | .cmyk | .calGray .. | .calRgb .. => true
  | .icc profile _ ranges =>
    ["GRAY", "RGB ", "CMYK"].contains (text (profile.extract 16 20).toList)
      -- One that nobody here can read is as good as the space that stands for it. Any other one has to lead both ways (0x4f7c6eb9, 0x42f553a9).
      && (ColorSpace.iccComponents? profile != some ranges.length || match Raster.Icc.Profile.read? profile with
        | some own => (own.way? .forward .relative).isNone || (own.way? .backward .relative).isSome
        | none => true)
  | _ => false

/-- Whether the numbers of a space are amounts of ink (11.3.4, 0x6644ed2b). -/
def ColorSpace.isSubtractive : ColorSpace → Bool
  | .cmyk | .separation .. | .deviceN .. => true
  | .icc _ _ ranges => ranges.length == 4
  | _ => false

end Pdf
