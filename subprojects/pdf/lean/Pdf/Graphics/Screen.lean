import Pdf.Graphics.Device
import Pdf.Profile

/-!
# A screen (ISO 32000-2, 10.2 and 10.3)

What a device makes of the light of a color is its own (10.3.1, 0x635f12c2). This one is an sRGB screen. Its three lights and its white are
those of ITU-R BT.709 (1.3, 1.4), and its curve is that of sRGB as ITU-T T.800 has it (I.5.3.3). A color whose space has another white is
first seen under that of the screen, by the linear Bradford transformation of ICC.1:2022, annex E.3. What each browser's viewer does
instead is its profile's (spec 070 FR17).
-/

namespace Pdf

namespace Xyz

/-- The light of a white, by where it is on the plane of all colors, when it is as bright as light can be. -/
def ofWhite (x y : Rat) : Xyz := ⟨x / y, 1, (1 - x - y) / y⟩

def numbers (light : Xyz) : List Rat := [light.x, light.y, light.z]

end Xyz

/-- Three rows of three numbers. -/
structure Rows where
  first : Xyz
  second : Xyz
  third : Xyz
deriving Repr, DecidableEq, Inhabited

namespace Rows

def dot (a b : Xyz) : Rat := a.x * b.x + a.y * b.y + a.z * b.z

def apply (rows : Rows) (v : Xyz) : Xyz := ⟨dot rows.first v, dot rows.second v, dot rows.third v⟩

/-- The way back, for rows that have one: by the products of two of them each. -/
def inverse? (rows : Rows) : Option Rows :=
  let ⟨a, b, c⟩ := rows
  let cross (u v : Xyz) : Xyz := ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
  let (p, q, r) := (cross b c, cross c a, cross a b)
  let volume := dot a p
  if volume = 0 then none
  else some
    ⟨⟨p.x / volume, q.x / volume, r.x / volume⟩, ⟨p.y / volume, q.y / volume, r.y / volume⟩, ⟨p.z / volume, q.z / volume, r.z / volume⟩⟩

/-- spec 070 FR13: the way back leads to where it began. -/
theorem inverse_leads_back {rows back : Rows} (h : rows.inverse? = some back) (v : Xyz) : back.apply (rows.apply v) = v := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h', i⟩⟩ := rows
  obtain ⟨x, y, z⟩ := v
  simp only [inverse?] at h
  split at h
  · simp at h
  · next isThere =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [dot] at isThere
    simp only [apply, dot, Xyz.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind

end Rows

namespace Screen

/-- The white of the screen (BT.709, 1.4). -/
def white : Xyz := .ofWhite (3127 / 10000) (3290 / 10000)

/-- The space whose light is what the screen gives for red, green and blue without its curve: `ColorSpace.ofChromaticities` has the light
of each of the three for where they are (BT.709, 1.3). -/
def lights : Xyz × Xyz × Xyz :=
  (ColorSpace.ofChromaticities (64 / 100, 33 / 100) (30 / 100, 60 / 100) (15 / 100, 6 / 100) (3127 / 10000, 3290 / 10000)).2

/-- From three columns to three rows. -/
def rowsOf (columns : Xyz × Xyz × Xyz) : Rows :=
  let (a, b, c) := columns
  ⟨⟨a.x, b.x, c.x⟩, ⟨a.y, b.y, c.y⟩, ⟨a.z, b.z, c.z⟩⟩

/-- From light to how much of each of the three the screen has to give. -/
def fromLight : Rows := (rowsOf lights).inverse?.get (by decide +kernel)

/-- The cones of an eye (ICC.1:2022, E.3, equation E.1). -/
def cones : Rows :=
  ⟨⟨8951 / 10000, 2664 / 10000, -1614 / 10000⟩, ⟨-7502 / 10000, 17135 / 10000, 367 / 10000⟩, ⟨389 / 10000, -685 / 10000, 10296 / 10000⟩⟩

/-- A light under another white, that looks as it did under its own (equations E.2 to E.4). -/
def adapted (own other light : Xyz) : Xyz :=
  if own = other then light
  else
    let (a, b, c) := (cones.apply own, cones.apply other, cones.apply light)
    let part (own other x : Rat) : Rat := if own = 0 then x else x * other / own
    (cones.inverse?.get (by decide +kernel)).apply ⟨part a.x b.x c.x, part a.y b.y c.y, part a.z b.z c.z⟩

/-- The largest number whose cube is not above another one, from a number on that is not below it. Each step is one of Newton's, and it ends where the next
one would not be smaller. -/
def cubeRootFrom (n : Nat) : (fuel x : Nat) → Nat
  | 0, x => x
  | fuel + 1, x => let next := (2 * x + n / (x * x)) / 3; if next < x then cubeRootFrom n fuel next else x

def cubeRoot (n : Nat) : Nat := let most := 2 ^ (n.log2 / 3 + 1); cubeRootFrom n most most

/-- The value of a component for how much light it has to give: the way back from I-2 and I-3 of T.800 (I.5.3.3), which leads from the
value to the light. The power 10/24 is the twelfth root of the fifth power. It is right to about 40 binary digits, far more than a screen has, for every
pixel asks for three of them. -/
def curve (light : Rat) : Except FunctionFailure Rat :=
  let light := max 0 (min 1 light)
  -- The straight part ends where the value is 0.04045.
  if light ≤ 4045 / 100000 / (1292 / 100) then .ok (light * (1292 / 100))
  else
    let fifth := (light * 2 ^ 96).floor.toNat ^ 5
    .ok (1055 / 1000 * mkRat (cubeRoot fifth).sqrt.sqrt (2 ^ 40) - 55 / 1000)

/-- Red, green and blue of the screen for a light under a white. As they are, whatever the white, for the intent that wants the light
itself (8.6.5.8, table 69). -/
def rgbOf (own : Xyz) (intent : Intent) (light : Xyz) : Except FunctionFailure (Rat × Rat × Rat) := do
  let part := fromLight.apply (if intent = .absolute then light else adapted own white light)
  return (← curve part.x, ← curve part.y, ← curve part.z)

/-! ### Profiles of the ICC -/

/-- The white of the space in which two profiles meet (ICC.1:2022, 6.3.4.3). -/
def connected : Xyz := let (x, y, z) := Raster.Icc.white; ⟨x, y, z⟩

/-- How many binary digits are worked out of a color by a profile. -/
def digits : Nat := 48

/-- The profile that some bytes are, for colors with so many components (8.6.5.5: 0x1a25febc, 0xf0742381): one of another space is none for them. Firefox's viewer
takes one of any version, and none of `Lab`. -/
def profile? (who : Profile) (bytes : ByteArray) (size : Nat) : Option Raster.Icc.Profile := do
  let isLab := text (bytes.extract 16 20).toList = "Lab "
  guard (if who = .firefox then ColorSpace.iccChannels? bytes = some size && !isLab else ColorSpace.iccComponents? bytes = some size)
  Raster.Icc.Profile.read? bytes

/-- An intent as profiles have it. -/
def intentOf : Intent → Raster.Icc.Intent
  | .absolute => .absolute
  | .relative => .relative
  | .saturation => .saturation
  | .perceptual => .perceptual

/-- The components of a color as the tags of a profile have them, each from 0 to 1. `L*`, `a*` and `b*` stand in each type of tag in a way of its own
(ICC.1:2022, 6.3.4.2). -/
def partsFor (own : Raster.Icc.Profile) (intent : Raster.Icc.Intent) (color : List Rat) : List Rat :=
  let color := ((ColorSpace.iccRanges own.data color.length).zip color).map fun (range, x) => range.clip x
  if own.header.space ≠ Raster.Icc.code "Lab " then color
  else
    let encoding : Raster.Icc.Encoding :=
      if (own.tag? ("D2B" ++ intent.direct)).isSome then .real true
      else match own.tag? ("A2B" ++ intent.table) <|> own.tag? "A2B0" with
        | some tag => if own.typeOf tag = Raster.Icc.code "mft2" then .older else .lab
        | none => .lab
    (encoding.scales.zip color).map fun ((scale, more), x) => (x - more) / scale

/-- The light of a color of a profile (8.6.5.5, 0xcdfeaaec). The absolute intent has the light of the medium itself (ICC.1:2022, 6.3.2.2). -/
def lightBy? (own : Raster.Icc.Profile) (intent : Raster.Icc.Intent) (color : List Rat) : Option Xyz := do
  let (x, y, z) ← own.connected? digits intent ((partsFor own intent color).map (Raster.Real.ofRat digits))
  let (a, b, c) := if intent = .absolute && !own.isDirect .forward then own.mediaWhite else Raster.Icc.white
  return ⟨x.middle.toRat * a / connected.x, y.middle.toRat * b / connected.y, z.middle.toRat * c / connected.z⟩

/-- What Little CMS takes for black where the darkest color of a device has this light (`BlackPointAsDarkerColorant`): one whose `L*` is above 50 gets 50, and one above
95 gets 0, for the other end of its axis will be the black one. `a*` and `b*` stay. -/
def asBlack (light : Xyz) : Xyz :=
  let of (x : Rat) := Raster.Real.ofRat digits x
  match Raster.Icc.toLab? digits (of light.x, of light.y, of light.z) with
  | some (l, a, b) =>
    let own := l.middle.toRat
    if 0 ≤ own && own ≤ 50 then light
    else let (x, y, z) := Raster.Icc.toXyz digits (of (if own < 0 || 95 < own then 0 else 50), a, b); ⟨x.middle.toRat, y.middle.toRat, z.middle.toRat⟩
  | none => light

/-- The black of a profile for Chromium's viewer, in which Little CMS moves it to that of the screen (`cmsDetectBlackPoint`): the light of the darkest color of the device, or
the black that the perceptual intent of version 4 is made for where the profile has tables of that version. -/
def darkestOf (own : Raster.Icc.Profile) (size : Nat) : Xyz :=
  let has (names : List String) : Bool := names.all fun name => (own.tag? name).isSome
  let hasCurves := if own.header.space = Raster.Icc.code "GRAY" then has ["kTRC"]
    else own.header.space = Raster.Icc.code "RGB " && has ["rXYZ", "gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC"]
  let isNew := 4 ≤ own.header.major
  if !hasCurves && isNew then let (x, y, z) := Raster.Icc.darkest; ⟨x, y, z⟩
  else if !hasCurves && !has ["A2B0"] then ⟨0, 0, 0⟩
  else ((lightBy? own (if isNew then .relative else .perceptual) (List.replicate size (if size = 4 then 1 else 0))).map asBlack).getD ⟨0, 0, 0⟩

/-- The light of a color by a profile, with the white and the black of that. Both viewers take the way for the perceptual intent, whatever a page or the
profile says (`docs/spec-issues/pdf-rendering-intents-in-viewers.md`), and so does every screen here. -/
def ofProfile? (who : Profile) (bytes : ByteArray) (_ : Intent) (color : List Rat) : Option (Xyz × Xyz × Xyz) := do
  let own ← profile? who bytes color.length
  let light ← lightBy? own .perceptual color
  if who ≠ .chromium then return (connected, ⟨0, 0, 0⟩, light)
  let black := darkestOf own color.length
  let moved (x black white : Rat) : Rat := (x - black) * white / (white - black)
  return (connected, black, ⟨moved light.x black.x connected.x, moved light.y black.y connected.y, moved light.z black.z connected.z⟩)

/-- The same by the text, for a device that is no screen: the intent counts (8.6.5.8, table 69). -/
def ofProfileByText? (bytes : ByteArray) (intent : Intent) (color : List Rat) : Option (Xyz × Xyz × Xyz) := do
  let own ← profile? .standard bytes color.length
  return (connected, ⟨0, 0, 0⟩, ← lightBy? own (intentOf intent) color)

/-- The color of a profile for a light under its white: the way back, for a space in which colors are mixed (8.6.5.5, 0x4d5ef43b). -/
def toProfile? (bytes : ByteArray) (size : Nat) (intent : Intent) (light : Xyz) : Option (List Rat) := do
  let own ← profile? .standard bytes size
  let of (x : Rat) := Raster.Real.ofRat digits x
  let color ← own.device? digits (intentOf intent) (of light.x, of light.y, of light.z)
  return color.map fun x => ColorSpace.unit.clip x.middle.toRat

/-- The numbers of a space for a light: those of a space of the device from red, green and blue by the formulas of 10.4.2, and those of a
space of CIE in which colors are mixed by the way back through its own functions (8.6.5.2, 8.6.5.3), if there is one. A profile that nobody
here understands is as good as the space that stands for it. -/
def numbersOf (own : Xyz) (intent : Intent) (light : Xyz) : (target : ColorSpace) → Except FunctionFailure (List Rat)
  | .calGray white _ gamma => do return [← back gamma (adapted own white light).y]
  | .calRgb white _ (g₁, g₂, g₃) columns => do
    let some rows := (rowsOf columns).inverse? | throw .undefinedResult
    let part := rows.apply (adapted own white light)
    return [← back g₁ part.x, ← back g₂ part.y, ← back g₃ part.z]
  | .icc profile alternate ranges => match toProfile? profile ranges.length intent (adapted own connected light) with
    | some color => .ok color
    | none => numbersOf own intent light alternate
  | .gray => do let (r, g, b) ← rgbOf own intent light; return [grayOfRgb r g b]
  | .cmyk => do let (r, g, b) ← rgbOf own intent light; cmykOfRgb .ok .ok r g b
  | _ => do let (r, g, b) ← rgbOf own intent light; return [r, g, b]
where
  back (gamma x : Rat) : Except FunctionFailure Rat := (Function.power (max 0 x) (1 / gamma)).map ColorSpace.unit.clip

/-- The same with what the state says of black. Where that is to be moved to the black of the screen, another standard says how (8.6.5.9,
0x985c5ca6), which is not here; where it is left to whoever shows the page (0x0baee015), nothing is moved. -/
def ofLight (target : ColorSpace) (own _black : Xyz) (intent : Intent) (blackPoint : Option Bool) (light : Xyz)
    : Except FunctionFailure (List Rat) :=
  if blackPoint = some true then .error (.wrong (.unsupported "to move the black of a color to that of the screen (8.6.5.9, by ISO 18619)"))
  else numbersOf own intent light target

/-- A device with the lights of the screen that does as the text says: it asks how a color is to come out. -/
def byText : Device := { space := .rgb, ofLight, ofProfile? := ofProfileByText? }

/-- The screen as a device, for who shows a page on it. Both viewers show white as white, whatever a page says of how its colors are to come out
(`docs/spec-issues/pdf-rendering-intents-in-viewers.md`), and none asks what it says of their black. -/
def device (who : Profile := .standard) : Device where
  space := .rgb
  ofLight target own black _ blackPoint light := ofLight target own black .relative (if who = .standard then blackPoint else none) light
  ofProfile? := ofProfile? who
  isScreen := true

/-- spec 070 FR13: the three lights of the screen are its white together, whatever a color was seen under white stays white, and black
black. A page that wants its black moved is told that nobody does that here. -/
def whites_stay_white : Bool :=
  let d50 : Xyz := .ofWhite (3457 / 10000) (3585 / 10000)
  let (a, b, c) := lights
  let rgb (own : Xyz) (intent : Intent) (light : Xyz) := (rgbOf own intent light).toOption
  (⟨a.x + b.x + c.x, a.y + b.y + c.y, a.z + b.z + c.z⟩ : Xyz) == white
    && rgb white .relative white == some (1, 1, 1) && rgb d50 .relative d50 == some (1, 1, 1)
    && rgb d50 .relative ⟨0, 0, 0⟩ == some (0, 0, 0) && (rgb d50 .absolute d50).any (· != (1, 1, 1))
    && (ofLight .rgb d50 ⟨0, 0, 0⟩ .relative (some false) d50).toOption == some [1, 1, 1]
    && ofLight .rgb d50 ⟨0, 0, 0⟩ .relative (some true) d50 matches .error (.wrong (.unsupported _))

#guard whites_stay_white

end Screen

end Pdf
