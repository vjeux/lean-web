import Pdf.DeviceTest
import Pdf.Graphics.Picture
import Pdf.Graphics.Screen
import Raster.Color.IccTest

/-!
# Lines, clips, patterns and inks, and colors by ICC profiles (ISO 32000-2, 8.4 to 8.7 and 11)

What a screen shows as the viewers of browsers do, against the text, `pdf/viewers` asks (`tests/profiles/iso32000-2/`). Here both are side by side: `PageTest.screen` and
`DeviceTest.press` go by the text alone.
-/

namespace Pdf.PaintTest

open Raster (Point)
open PageTest DeviceTest
open Raster.IccTest (made common display lut16 table xyz)

/-- The colors of a page at some places, counted from its lower left corner. -/
def colorsOn (device : Device) (own : Case) (points : List (Rat × Rat)) (profile : Profile := .standard) (asPixels : Bool := false) : Option (List (List Rat)) := do
  let sheet ← sheet? own device 1 { reading with profile } asPixels
  points.mapM fun (x, y) => (sheet.at sheet.medium ⟨x, 100 - y⟩).toOption

def named (key : String) (entries : Dictionary) : Dictionary := [(key, .dictionary entries)]

/-! ## Lines, clips and cells -/

/-- spec 070 FR12: a dash that goes once around a closed subpath is joined where it begins (8.4.3.4/5), and one that ends before isn't. A line without a width has no miter
(8.4.3.5/5). -/
def corners_of_dashes_and_hairlines : Bool :=
  let square (dash : String) : Case := { draws := s!"4 w {dash} d 10 10 20 20 re S" }
  (square "[100] 0").has [(9, 9, black), (9, 20, black), (31, 31, black), (20, 20, white)]
    -- 50 of the way around: until the middle of the upper side.
    && (square "[100] 50").has [(9, 9, white), (11, 9, black), (25, 31, black), (15, 30, white), (10, 20, white)]
    && (square "[30 10] 0").has [(9, 9, white), (10, 21, black), (10, 15, white)]
    && Case.has { draws := "0 w 10 10 m 50 10 l 10 20 l S" } [(30, 10, black), (54, 951 / 100, white)]
    && Case.has { draws := "1 w 10 10 m 50 10 l 10 20 l S" } [(54, 951 / 100, black)]

#guard corners_of_dashes_and_hairlines

/-- spec 070 FR12: a clip has the pixel that a fill has for a subpath of one place (8.5.4/5, 8.5.3.3.1/4), also inside of another clip, and on a screen neither has one that is only
closed. -/
def clips_have_what_fills_have : Bool :=
  let all := " 0 g 0 0 100 100 re f"
  let shown (device : Device) (draws : String) (profile : Profile := .standard) := colorsOn device { draws } [(41 / 2, 41 / 2), (45 / 2, 41 / 2)] profile true
  let (place, closed) := ("20.5 20.5 m 20.5 20.5 l ", "20.5 20.5 m h ")
  [place ++ "f", closed ++ "f", place ++ "W n" ++ all, "10 10 20 20 re W n " ++ place ++ "W n" ++ all, place ++ "W n 10 10 20 20 re W n" ++ all].all
      (fun draws => shown screen draws == some [black, white])
    && shown screen ("50 50 20 20 re W n " ++ place ++ "W n" ++ all) == some [white, white]
    && shown Screen.device (place ++ "f") == some [black, white] && shown Screen.device (place ++ "f") .firefox == some [white, white]
    && [closed ++ "f", place ++ "W n" ++ all].all fun draws => shown Screen.device draws == some [white, white]

#guard clips_have_what_fills_have

/-- spec 070 FR13: the cell of a pattern is a group that isn't isolated (11.6.7/4): what multiplies in it meets the page below it. On a screen that is so only for a cell that is larger than
what it is painted on, and never in Firefox's viewer. -/
def cells_meet_what_is_below : Bool :=
  let own (size : Int) : Case := {
    draws := "1 0 0 rg 0 0 100 100 re f /Pattern cs /P scn 20 20 40 40 re f", resources := named "Pattern" [("P", .reference 5 0)]
    others := [.stream [("PatternType", .integer 1), ("PaintType", .integer 1), ("TilingType", .integer 1), ("BBox", integers [0, 0, size, size]), ("XStep", .integer size),
      ("YStep", .integer size), ("Resources", .dictionary (named "ExtGState" (named "M" [("BM", name "Multiply")])))] s!"/M gs 0 1 0 rg 0 0 {size} {size} re f".toUTF8] }
  let shown (device : Device) (size : Int) (profile : Profile := .standard) := colorsOn device (own size) [(30, 30), (70, 70)] profile
  shown screen 10 == some [black, red] && shown screen 100 == some [black, red] && shown Screen.device 10 == some [green, red]
    && shown Screen.device 100 == some [black, red] && shown Screen.device 100 .chromium == some [black, red] && shown Screen.device 100 .firefox == some [green, red]

#guard cells_meet_what_is_below

/-- spec 070 FR13: a cell that is larger than its steps stays as it is where it would be distorted by more than a pixel (table 74/16), and only its steps become whole. -/
def large_cells_stay : Bool :=
  let cell (size : Rat) (type : Int := 1) : TilingPattern := { isColored := true, tilingType := type, box := ⟨0, 0, size, size⟩, xStep := 104 / 10, yStep := 104 / 10, resources := []
                                                               matrix := {}, content := .empty }
  let state := GraphicsState.initial {} ⟨0, 0, 1, 1⟩
  let own (size : Rat) (type : Int := 1) := (Layer.cellMatrix (cell size type) state, (Layer.cellSteps (cell size type) state).xStep)
  own 100 == ({}, 10) && own 10 == (⟨100 / 104, 0, 0, 100 / 104, 0, 0⟩, 104 / 10) && own 100 2 == ({}, 104 / 10) && own 100 3 == (⟨100 / 104, 0, 0, 100 / 104, 0, 0⟩, 104 / 10)

#guard large_cells_stay

/-- spec 070 FR13: where all circles of a shading touch each other in one point, that has the color of the last one (8.7.4.5.4/18), and the line across them there has none. -/
def circles_that_touch_end_with_the_last : Bool :=
  let at' (p : Point) := Shading.radialParameter? ⟨10, 20⟩ 2 ⟨14, 20⟩ 6 (0, 1) (false, false) p
  at' ⟨8, 20⟩ == some 1 && at' ⟨8, 25⟩ == none && at' ⟨12, 20⟩ == some 0 && at' ⟨20, 20⟩ == some 1

#guard circles_that_touch_end_with_the_last

/-! ## Inks -/

/-- A space of one ink that is a part of red, and one that has no function where one has to be. -/
def ink (ink : String) : Object := .array [name "Separation", name ink, name "DeviceRGB", .dictionary [("FunctionType", .integer 2), ("Domain", integers [0, 1]), ("C0", integers [1, 1, 1]),
  ("C1", integers [1, 0, 0]), ("N", .integer 1)]]
def broken (ink : String) : Object := .array [name "Separation", name ink, name "DeviceRGB", .integer 1]

/-- spec 070 FR13: the inks `All` and `None` need no tint transformation (8.6.6.4/22): one is every ink of a press, and the other one none. On a screen both viewers take the tint transformation
of `All`, and where there is none each light gets the tint. -/
def all_and_none_need_no_function : Bool :=
  let spaces := named "ColorSpace" [("A", ink "All"), ("B", broken "All"), ("N", ink "None"), ("M", broken "None"), ("S", broken "Gold")]
  let shown (device : Device) (space : String) (profile : Profile := .standard) :=
    (colorsOn device { draws := s!"/{space} cs 0.25 scn 0 0 100 100 re f", resources := spaces } [(50, 50)] profile).bind (·.head?)
  let quarter : List Rat := List.replicate 4 (1 / 4)
  shown press "A" == some quarter && shown press "B" == some quarter && shown press "N" == some [0, 0, 0, 0] && shown press "M" == some [0, 0, 0, 0] && shown press "S" == none
    && shown Screen.device "A" == some [1, 3 / 4, 3 / 4] && shown Screen.device "B" == some [1 / 4, 1 / 4, 1 / 4] && shown Screen.device "N" == some white
    && shown Screen.device "N" .chromium == some white && shown Screen.device "N" .firefox == some [1, 3 / 4, 3 / 4]

#guard all_and_none_need_no_function

/-- spec 070 FR13: a group that mixes its colors by a profile for four inks is one of `DeviceCMYK` in all that this means (8.6.5.7/3 to /6, 11.7.2/3, /8): an ink of which a color has nothing stays as
it is with the overprint mode 1, and `Cyan` is one of its components on any device but a screen (`docs/spec-issues/pdf-inks-of-a-group-with-a-profile.md`). -/
def profiles_for_four_inks_keep_their_meaning : Bool :=
  let four : ColorSpace := .icc .empty .cmyk (List.replicate 4 (0, 1))
  let half : List Rat := List.replicate 4 (1 / 2)
  let over (space : ColorSpace) := overprinting { space } .directCmyk 1 half [0, 1, 0, 0]
  let has (device : Device) (space : ColorSpace) := InkContext.has { device, place := { version := ⟨2, 0⟩ }, mixing := { space }, state := {} } "Cyan"
  over four == [1 / 2, 1, 1 / 2, 1 / 2] && over .cmyk == over four && has press four && has press .cmyk && has screen four && !has screen .cmyk && !has press .rgb && !has Screen.device four

#guard profiles_for_four_inks_keep_their_meaning

/-- spec 070 FR13: on a device that can't overprint it makes no difference for a path that is filled and drawn whether it is to (8.6.7/12, 11.7.4.4/5). -/
def overprint_needs_a_device_for_it : Bool :=
  let own (overprints : Bool) : Case := {
    draws := "/G gs 1 0 0 rg 0 0 1 RG 10 w 20 20 60 60 re B"
    resources := named "ExtGState" (named "G" [("ca", .real (1 / 2)), ("CA", .real (1 / 2)), ("AIS", .boolean true), ("OP", .boolean overprints), ("op", .boolean overprints)]) }
  let shown (device : Device) (overprints : Bool) := colorsOn device (own overprints) [(22, 50), (50, 50)]
  let other : Device := { screen with supportsOverprint := true }
  (shown screen true).isSome && shown screen true == shown screen false && shown other true != shown other false

#guard overprint_needs_a_device_for_it

/-! ## How colors are to come out -/

/-- spec 070 FR13: a shading pattern has its own rendering intent and its own word about black (table 75/4, /5; 11.6.7/8 to /10), and not those that count when something is painted with it. -/
def patterns_have_intents_of_their_own : Bool :=
  let part (b : Bool) : Rat := if b then 1 else 0
  let asked (intent : Intent) (black : Option Bool) : List Rat := [part (intent == .perceptual), part (black == some true), part (intent == .saturation)]
  let device : Device := { space := .rgb, ofProfile? := fun _ _ _ => none, ofLight := fun _ _ _ intent black _ => .ok (asked intent black) }
  let gray : Object := .array [name "CalGray", .dictionary [("WhitePoint", .array [.real (19 / 20), .integer 1, .real (109 / 100)])]]
  let shading : Object := .dictionary [("ShadingType", .integer 2), ("ColorSpace", gray), ("Coords", integers [0, 0, 100, 0]), ("Function", .dictionary [("FunctionType", .integer 2),
    ("Domain", integers [0, 1]), ("C0", integers [0]), ("C1", integers [1]), ("N", .integer 1)])]
  let shown (draws : String) (state : Dictionary) :=
    let pattern := named "P" [("PatternType", .integer 2), ("Shading", shading), ("ExtGState", .dictionary state)]
    let own : Case := { draws := "/Saturation ri " ++ draws ++ " 0 0 100 100 re f", resources := named "ColorSpace" [("G", gray)] ++ named "Pattern" pattern }
    colorsOn device own [(50, 50)]
  shown "/G cs 1 sc" [] == some [blue] && shown "/Pattern cs /P scn" [] == some [black]
    && shown "/Pattern cs /P scn" [("RI", name "Perceptual"), ("UseBlackPtComp", name "ON")] == some [[1, 1, 0]]

#guard patterns_have_intents_of_their_own

/-! ## ICC profiles -/

def place : Place := { version := ⟨2, 0⟩ }

/-- What a file says of a space with a profile. -/
def based (n : Int) (profile : ByteArray) (more : Dictionary := []) : Option ColorSpace :=
  (ColorSpace.read place [] (.array [name "ICCBased", .stream ([("N", .integer n)] ++ more) profile])).toOption

/-- A profile of gray that has one light for all numbers, in `X`, `Y` and `Z` of the white D50, by a table for each intent. -/
def constant (version : Nat) (ways : List (String × Nat × Nat × Nat)) : ByteArray :=
  made { version, class_ := "scnr", space := "GRAY" } (common ++ ways.map fun (tag, x, y, z) =>
    (tag, lut16 1 3 2 [1, 0, 0, 0, 1, 0, 0, 0, 1] [[0, 65535]] [x, y, z, x, y, z] (List.replicate 3 [0, 65535])))

/-- A color by a space on a device, in 255ths. -/
def bytesOn (device : Device) (space : Option ColorSpace) (color : List Rat) (intent : Intent := .relative) : Option (List Int) := do
  return (← (device.convert { intent } .rgb (← space) color).toOption).map fun x => (255 * x + 1 / 2).floor

/-- spec 070 FR13: a color of an `ICCBased` space is the light that its profile gives it (8.6.5.5/9, /10, /23), also in `L*a*b*`, with the values that the profile allows, whatever
`Range` says (table 65/11). A profile for another number of components, or one of a version that isn't to be read, leaves it to the space that stands for it (table 65/2, /3). -/
def profiles_give_their_colors : Bool :=
  let (rgb, gray) := (made {} display, made { space := "GRAY" } (common ++ [("kTRC", table [65535, 0])]))
  let corners := (List.range 8).flatMap fun i => [65535 * (i / 4), 65535 * (i / 2 % 2), 65535 * (i % 2)]
  let lab := made { class_ := "spac", space := "Lab ", connection := "Lab " } (common ++ [("A2B0", lut16 3 3 2 [1, 0, 0, 0, 1, 0, 0, 0, 1] (List.replicate 3 [0, 65535]) corners
    (List.replicate 3 [0, 65535]))])
  let shown (space : Option ColorSpace) (color : List Rat) (profile : Profile := .standard) := bytesOn (Screen.device profile) space color
  let own := based 3 rgb
  let near (a : Option (List Int)) (b : List Int) : Bool := a.any fun a => a.length = b.length && (a.zip b).all fun (x, y) => -2 ≤ x - y && x - y ≤ 2
  -- The lights of these columns are those of sRGB, whose curve is nearly the power 2.2.
  near (shown own [1, 0, 0]) [255, 0, 0] && near (shown own [1 / 2, 1 / 2, 1 / 2]) [128, 128, 128] && near (shown own [1 / 4, 1 / 2, 3 / 4]) [63, 128, 192]
    && near (shown (based 3 rgb [("Range", integers [0, 2, 0, 2, 0, 2])]) [2, 0, 0]) [255, 0, 0]
    && shown (based 1 gray) [1] == some [0, 0, 0] && near (shown (based 1 gray) [0]) [255, 255, 255]
    && shown (based 3 gray) [1, 0, 0] == some [255, 0, 0] && shown (based 1 rgb) [1] == some [255, 255, 255]
    && near (shown (based 3 lab) [100, 0, 0]) [255, 255, 255] && near (shown (based 3 lab) [100, 0, 0] .chromium) [255, 255, 255]
    && shown (based 3 lab) [100, 0, 0] .firefox == some [255, 0, 0] && (based 3 lab).map (·.ranges) == some [(0, 100), (-128, 127), (-128, 127)]
    && shown (based 1 (made { version := 0x05100000, space := "GRAY" } (common ++ [("kTRC", table [65535, 0])]))) [1] == some [255, 255, 255]
    && shown (based 1 (made { version := 0x05100000, space := "GRAY" } (common ++ [("kTRC", table [65535, 0])]))) [1] .firefox == some [0, 0, 0]

#guard profiles_give_their_colors

/-- spec 070 FR13: which way of a profile counts is said by the intent of the page (8.6.5.5/24, 8.6.5.8) for a device that goes by the text, and is the perceptual one on every screen. Chromium's viewer moves the black
of a profile to that of the screen, and the two others leave it where it is. -/
def intents_choose_the_way_of_a_profile : Bool :=
  -- Greener, redder and bluer than a screen can be.
  let own := based 1 (constant 0x02100000 [("A2B0", 8192, 29491, 1638), ("A2B1", 19660, 6553, 0), ("A2B2", 3276, 655, 29491)])
  let (r, g, b) : List Int × List Int × List Int := ([255, 0, 0], [0, 255, 0], [0, 0, 255])
  let all (device : Device) := [Intent.perceptual, .relative, .saturation, .absolute].map (bytesOn device own [0] ·)
  let dim := based 1 (constant 0x02100000 [("A2B0", 943, 979, 809)])
  all Screen.byText == [some g, some r, some b, some r] && [Profile.standard, .chromium, .firefox].all (fun who => all (Screen.device who) == List.replicate 4 (some g))
    && [Profile.standard, .firefox].all (fun who => (bytesOn (Screen.device who) dim [0]).any (·.all (40 < ·))) && bytesOn (Screen.device .chromium) dim [0] == some [0, 0, 0]

#guard intents_choose_the_way_of_a_profile

/-- spec 070 FR13: colors can be mixed in a gray, in red with green and blue and in four inks by a profile that leads both ways (11.3.4/12 to /14; 8.6.5.5/26, /27), and then a light becomes a color of it.
Spaces with other components, such as `HSV` and `L*u*v*`, and profiles without a way back are none of these. -/
def profiles_mix_colors_if_they_lead_back : Bool :=
  let can (profile : ByteArray) (n : Nat := 3) : Bool := (ColorSpace.icc profile (if n = 1 then .gray else .rgb) (List.replicate n ColorSpace.unit)).canBlend
  let own : ColorSpace := .icc (made {} display) .rgb (List.replicate 3 ColorSpace.unit)
  let back := (Screen.byText.convert {} own .rgb [1, 1 / 2, 0]).toOption
  can (made {} display) && ["HSV ", "Luv ", "Lab ", "XYZ "].all (fun space => !can (made { space } display)) && !can (constant 0x02100000 [("A2B0", 1, 2, 3)]) 1
    && can (made { space := "GRAY" } (common ++ [("kTRC", table [0, 65535])])) 1
    && back.any fun color => (color.zip [1, 1 / 2, 0]).all fun (a, b) => -1 / 100 < a - b && a - b < 1 / 100

#guard profiles_mix_colors_if_they_lead_back

/-- spec 070 FR13: the curve of the screen, whose power is worked out by roots, beside the power itself. -/
def curve_is_the_power : Bool :=
  (List.range 40).all fun n =>
    let light : Rat := (n : Rat) / 39
    match (Screen.curve light).toOption, (Function.power light (10 / 24)).toOption with
    | some own, some power => let other := if light ≤ 3130 / 1000000 then light * (1292 / 100) else 1055 / 1000 * power - 55 / 1000; -1 / 10 ^ 10 < own - other && own - other < 1 / 10 ^ 10
    | _, _ => false

#guard curve_is_the_power

/-- spec 070 FR13: the output intents of a page count for it, also where none of them has a profile (14.11.5/13), and those of the document only for a page without any. -/
def own_intents_count_alone : Bool :=
  let intents (more : Dictionary) : Object := .array [.dictionary ([("Type", name "OutputIntent"), ("S", name "GTS_PDFX"), ("OutputConditionIdentifier", .string "a".toUTF8)] ++ more)]
  let size (page : Dictionary) : Option (Option Nat) := do
    let own : Case := { draws := "", page, catalog := [("OutputIntents", intents [("DestOutputProfile", .reference 5 0)])], others := [.stream [("N", .integer 3)] .empty] }
    return (← sheet? own screen 1 { reading with followsIntents := true }).space.map (·.size)
  size [] == some (some 3) && size [("OutputIntents", intents [])] == some none

#guard own_intents_count_alone

end Pdf.PaintTest
