import Pdf.Graphics.Transparency

/-!
# Color spaces, profiles, shadings, overprinting and blend modes (ISO 32000-2, 8.6, 8.7.4, 11.3, 11.7.4)

Concrete unit and end-to-end checks for spec 070 FR13 covering shadings of types 1 and 4 to 7, ICC profiles and alternate fallbacks,
CIE and special color spaces, overprinting (`OP`, `op`, `OPM`), and all 16 blend modes.
-/

namespace Pdf.ShadingColorTest

open Raster (Point Transform)

private def place : Place := { version := ⟨2, 0⟩ }
private def nums (xs : List Rat) : Object := .array (xs.map .real)
private def ints (xs : List Int) : Object := .array (xs.map .integer)
private def white : Xyz := ⟨19 / 20, 1, 109 / 100⟩
private def black : Xyz := ⟨0, 0, 0⟩

/-- A device whose light conversion returns XYZ directly, and recognizes a single synthetic ICC header beginning with byte `0x42`. -/
private def profileDevice (space : ColorSpace := .rgb) (supportsOverprint : Bool := false) (inks : List String := []) : Device := {
  space
  ofLight := fun _ _ _ _ _ light => .ok [light.x, light.y, light.z]
  ofProfile? := fun profile _ color =>
    if profile[0]? == some 0x42 && color.length == 3 then
      some (white, black, ⟨color.headD 0 / 2, color.getD 1 0 / 2, color.getD 2 0 / 2⟩)
    else none
  supportsOverprint
  inks }

private def rgbDecode : List Int := [0, 255, 0, 255, 0, 1, 0, 1, 0, 1]

private def ptBytes (p : Nat × Nat) : List UInt8 := [p.1.toUInt8, p.2.toUInt8]
private def rgbBytes (r g b : Nat) : List UInt8 := [r.toUInt8, g.toUInt8, b.toUInt8]

private def meshStream (type : Int) (space : Object) (decode : List Int) (data : List UInt8) (extra : Dictionary := []) : Object :=
  .stream ([("ShadingType", .integer type), ("ColorSpace", space), ("BitsPerCoordinate", .integer 8), ("BitsPerComponent", .integer 8),
    ("Decode", ints decode)] ++ extra) ⟨data.toArray⟩

private def expFn (c0 c1 : List Int) : Object :=
  .dictionary [("FunctionType", .integer 2), ("Domain", ints [0, 1]), ("C0", ints c0), ("C1", ints c1), ("N", .integer 1)]

/-! ## Shadings of type 1: a function of the place -/

private def shading_type_1_cases : Bool :=
  -- Maps (x, y) to [x, y, (x + y) / 2].
  let calcFn : Object := .stream [("FunctionType", .integer 4), ("Domain", ints [0, 1, 0, 1]),
    ("Range", ints [0, 1, 0, 1, 0, 1])] "{ 1 index 1 index add 2 div }".toUTF8
  let mk (matrix : List Int) (extra : Dictionary := []) (fn : Object := calcFn) : Object :=
    .dictionary ([("ShadingType", .integer 1), ("ColorSpace", .name "DeviceRGB"), ("Domain", ints [0, 1, 0, 1]),
      ("Matrix", ints matrix), ("Function", fn)] ++ extra)
  let ok := match Shading.read place [] (mk [2, 0, 0, 4, 10, 20]) with
    | .ok s =>
      (s.colorAt? ⟨11, 21⟩).toOption == some (some [1 / 2, 1 / 4, 3 / 8])
        && (s.colorAt? ⟨12, 24⟩).toOption == some (some [1, 1, 1])
        && (s.colorAt? ⟨13, 22⟩).toOption == some none
    | .error _ => false
  let boxed := match Shading.read place [] (mk [2, 0, 0, 4, 10, 20] [("BBox", ints [10, 20, 11, 23])]) with
    | .ok s => (s.colorAt? ⟨11, 21⟩).toOption == some (some [1 / 2, 1 / 4, 3 / 8]) && (s.colorAt? ⟨12, 24⟩).toOption == some none
    | .error _ => false
  let singular := match Shading.read place [] (mk [1, 0, 0, 0, 0, 0]) with
    | .ok s => (s.colorAt? ⟨1, 0⟩).toOption == some none
    | .error _ => false
  let narrowFn : Object := .stream [("FunctionType", .integer 4), ("Domain", nums [0, 1 / 2, 0, 1]),
    ("Range", ints [0, 1, 0, 1, 0, 1])] "{ 1 index 1 index add 2 div }".toUTF8
  let defaultMatrix := match Shading.read place [] (.dictionary [("ShadingType", .integer 1), ("ColorSpace", .name "DeviceRGB"),
      ("Domain", ints [0, 1, 0, 1]), ("Function", calcFn)]) with
    | .ok s => (s.colorAt? ⟨1 / 2, 1 / 4⟩).toOption == some (some [1 / 2, 1 / 4, 3 / 8])
    | .error _ => false
  let rejected := (Shading.read place [] (mk [1, 0, 0, 1, 0, 0] [] narrowFn)).isOk == false
    && (Shading.read place [] (.dictionary [("ShadingType", .integer 1), ("ColorSpace", .name "DeviceRGB"),
      ("Domain", ints [0, 1, 0, 1])])).isOk == false
  ok && boxed && singular && defaultMatrix && rejected

/-! ## Shadings of type 4: triangles that say which edge they share -/

private def shading_type_4_cases : Bool :=
  -- Triangle (a, b, c) with flag 0, triangle (b, c, d) with flag 1, triangle (b, d, e) with flag 2.
  let data : List UInt8 :=
    [0] ++ ptBytes (0, 0) ++ rgbBytes 255 0 0
    ++ [0] ++ ptBytes (100, 0) ++ rgbBytes 0 255 0
    ++ [0] ++ ptBytes (0, 100) ++ rgbBytes 0 0 255
    ++ [1] ++ ptBytes (100, 100) ++ rgbBytes 255 255 0
    ++ [2] ++ ptBytes (200, 0) ++ rgbBytes 0 0 0
  let obj := meshStream 4 (.name "DeviceRGB") rgbDecode data [("BitsPerFlag", .integer 8)]
  let meshOk := match Shading.read place [] obj with
    | .ok s =>
      (s.colorAt? ⟨25, 25⟩).toOption == some (some [1 / 2, 1 / 4, 1 / 4])
        && (s.colorAt? ⟨75, 75⟩).toOption == some (some [1 / 2, 3 / 4, 1 / 4])
        && (s.colorAt? ⟨125, 25⟩).toOption == some (some [1 / 4, 3 / 4, 0])
        && (s.colorAt? ⟨250, 50⟩).toOption == some none
    | .error _ => false
  -- With a function mapping a single vertex value to RGB.
  let fnData : List UInt8 :=
    [0, 0, 0, 0] ++ [0, 100, 0, 255] ++ [0, 0, 100, 255]
  let fnObj := meshStream 4 (.name "DeviceRGB") [0, 255, 0, 255, 0, 1] fnData
    [("BitsPerFlag", .integer 8), ("Function", expFn [1, 0, 0] [0, 0, 1])]
  let fnOk := match Shading.read place [] fnObj with
    | .ok s => (s.colorAt? ⟨50, 0⟩).toOption == some (some [1 / 2, 0, 1 / 2]) && (s.colorAt? ⟨0, 0⟩).toOption == some (some [1, 0, 0])
    | .error _ => false
  -- With an Indexed base space converted directly when read; rejected when combined with a Function.
  let indexed : Object := .array [.name "Indexed", .name "DeviceRGB", .integer 1, .string ⟨#[255, 0, 0, 0, 0, 255]⟩]
  let idxData : List UInt8 := [0, 0, 0, 0] ++ [0, 100, 0, 1] ++ [0, 0, 100, 1]
  let idxObj := meshStream 4 indexed [0, 255, 0, 255, 0, 255] idxData [("BitsPerFlag", .integer 8)]
  let idxOk := match Shading.read place [] idxObj with
    | .ok s => (s.colorAt? ⟨50, 0⟩).toOption == some (some [1 / 2, 0, 1 / 2])
    | .error _ => false
  let idxWithFnRejected := (Shading.read place [] (meshStream 4 indexed [0, 255, 0, 255, 0, 1] idxData
    [("BitsPerFlag", .integer 8), ("Function", expFn [1, 0, 0] [0, 0, 1])])).isOk == false
  meshOk && fnOk && idxOk && idxWithFnRejected

/-! ## Shadings of type 5: triangles in rows -/

private def shading_type_5_cases : Bool :=
  -- 2 rows of 3 vertices (4 triangles). Component bytes 0, 51, 102, 153, 204, 255 map to 0, 1/5, 2/5, 3/5, 4/5, 1.
  let data : List UInt8 :=
    ptBytes (0, 0) ++ [0] ++ ptBytes (50, 0) ++ [51] ++ ptBytes (100, 0) ++ [102]
    ++ ptBytes (0, 50) ++ [153] ++ ptBytes (50, 50) ++ [204] ++ ptBytes (100, 50) ++ [255]
  let mk (perRow : Int) : Object :=
    meshStream 5 (.name "DeviceGray") [0, 255, 0, 255, 0, 1] data [("VerticesPerRow", .integer perRow)]
  let ok := match Shading.read place [] (mk 3) with
    | .ok s =>
      (s.colorAt? ⟨10, 10⟩).toOption == some (some [4 / 25])
        && (s.colorAt? ⟨40, 40⟩).toOption == some (some [16 / 25])
        && (s.colorAt? ⟨90, 40⟩).toOption == some (some [21 / 25])
        && (s.colorAt? ⟨110, 25⟩).toOption == some none
    | .error _ => false
  let rejected := (Shading.read place [] (mk 1)).isOk == false && (Shading.read place [] (mk 4)).isOk == false
  ok && rejected

/-! ## Shadings of type 6: patches with twelve points -/

private def shading_type_6_cases : Bool :=
  -- Square [0, 90] x [0, 90] with 12 border points in table 84 order.
  let border1 : List (Nat × Nat) := [
    (0, 0), (0, 30), (0, 60), (0, 90),
    (30, 90), (60, 90), (90, 90),
    (90, 60), (90, 30), (90, 0),
    (60, 0), (30, 0)]
  -- Flag 1 attaches to the top edge (0,90)..(90,90) and extends to [0, 90] x [90, 180].
  let more2 : List (Nat × Nat) := [
    (90, 120), (90, 150), (90, 180),
    (60, 180), (30, 180), (0, 180),
    (0, 150), (0, 120)]
  let data : List UInt8 :=
    [0] ++ border1.flatMap ptBytes ++ rgbBytes 255 0 0 ++ rgbBytes 0 255 0 ++ rgbBytes 0 0 255 ++ rgbBytes 255 255 0
    ++ [1] ++ more2.flatMap ptBytes ++ rgbBytes 255 255 255 ++ rgbBytes 0 0 0
  let obj := meshStream 6 (.name "DeviceRGB") rgbDecode data [("BitsPerFlag", .integer 8)]
  match Shading.read place [] obj with
  | .ok s =>
    let innerOk := match s.shape with
      | .patches (p1 :: _) =>
        p1.point 1 1 == ⟨30, 30⟩ && p1.point 1 2 == ⟨30, 60⟩ && p1.point 2 2 == ⟨60, 60⟩ && p1.point 2 1 == ⟨60, 30⟩
          && Shading.coons (fun i j => (p1.point i j).x) (1 / 2) (1 / 2) == 45
          && Shading.coons (fun i j => (p1.point i j).y) (1 / 2) (1 / 2) == 45
      | _ => false
    innerOk
      && (s.colorAt? ⟨45, 45⟩).toOption == some (some [1 / 2, 1 / 2, 1 / 4])
      && (s.colorAt? ⟨45, 135⟩).toOption == some (some [1 / 4, 1 / 2, 1 / 2])
      && (s.colorAt? ⟨120, 45⟩).toOption == some none
  | .error _ => false

/-! ## Shadings of type 7: patches with sixteen points -/

private def shading_type_7_cases : Bool :=
  -- Patch 1: [0, 90] x [0, 90] with all 4 inner control points shifted by (+16, +16) relative to the Coons points.
  let border1 : List (Nat × Nat) := [
    (0, 0), (0, 30), (0, 60), (0, 90),
    (30, 90), (60, 90), (90, 90),
    (90, 60), (90, 30), (90, 0),
    (60, 0), (30, 0)]
  let inner1 : List (Nat × Nat) := [(46, 46), (46, 76), (76, 76), (76, 46)]
  -- Flag 2 attaches to the right edge (90,90),(90,60),(90,30),(90,0) and extends to [90, 180] x [0, 90].
  let border2 : List (Nat × Nat) := [
    (120, 0), (150, 0), (180, 0),
    (180, 30), (180, 60), (180, 90),
    (150, 90), (120, 90)]
  let inner2 : List (Nat × Nat) := [(120, 60), (120, 30), (150, 30), (150, 60)]
  let data : List UInt8 :=
    [0] ++ (border1 ++ inner1).flatMap ptBytes ++ rgbBytes 255 0 0 ++ rgbBytes 0 255 0 ++ rgbBytes 0 0 255 ++ rgbBytes 0 0 0
    ++ [2] ++ (border2 ++ inner2).flatMap ptBytes ++ rgbBytes 255 255 255 ++ rgbBytes 255 0 0
  let obj := meshStream 7 (.name "DeviceRGB") rgbDecode data [("BitsPerFlag", .integer 8)]
  match Shading.read place [] obj with
  | .ok s =>
    let surfaceOk := match s.shape with
      | .patches [p1, p2] =>
        -- 4 * (3/8 * 3/8) * 16 = 9, so center shifts from (45, 45) to (54, 54).
        p1.at (1 / 2) (1 / 2) == ⟨54, 54⟩
          && p1.valuesAt (1 / 2) (1 / 2) == [1 / 4, 1 / 4, 1 / 4]
          && p2.at (1 / 2) (1 / 2) == ⟨135, 45⟩
          && p2.valuesAt (1 / 2) (1 / 2) == [1 / 2, 1 / 4, 1 / 2]
      | _ => false
    surfaceOk
      && (s.colorAt? ⟨54, 54⟩).toOption == some (some [1 / 4, 1 / 4, 1 / 4])
      && (s.colorAt? ⟨135, 45⟩).toOption == some (some [1 / 2, 1 / 4, 1 / 2])
      && (s.colorAt? ⟨200, 45⟩).toOption == some none
  | .error _ => false

/-! ## Overprinting (`OP`, `op`, `OPM`) -/

private def overprinting_cases : Bool :=
  let base : GraphicsState := {}
  let s1 := base.apply place base false false [("OP", .boolean true)]
  let s2 := base.apply place base false false [("OP", .boolean true), ("op", .boolean false), ("OPM", .integer 1)]
  let s3 := base.apply place base false false [("OP", .boolean false), ("op", .boolean true)]
  let stateOk :=
    s1.strokingOverprint == true && s1.nonstrokingOverprint == true && s1.overprintMode == 0
      && s2.strokingOverprint == true && s2.nonstrokingOverprint == false && s2.overprintMode == 1
      && s3.strokingOverprint == false && s3.nonstrokingOverprint == true
  -- Direct overprinted rules across all Inking variants and OPM 0 vs 1.
  let rulesOk :=
    overprinted .directCmyk false 1 true true 0 (1 / 2) 0 == 0
      && overprinted .directCmyk true 0 true true 0 (1 / 2) 0 == 0
      && overprinted .directCmyk true 1 true true 0 (1 / 2) 0 == 1 / 2
      && overprinted .directCmyk true 1 true true 0 (1 / 2) (1 / 4) == 1 / 4
      && overprinted .directCmyk true 1 false true 0 (1 / 2) 0 == 0
      && overprinted .directCmyk true 1 true false 4 (3 / 4) (1 / 4) == 3 / 4
      && overprinted .process true 1 true true 1 (1 / 2) 0 == 0
      && overprinted .process true 1 true false 4 (3 / 4) (1 / 4) == 3 / 4
      && overprinted (.spots [4]) true 0 true false 4 (3 / 4) (1 / 4) == 1 / 4
      && overprinted (.spots [4]) true 0 true true 0 (1 / 2) (1 / 4) == 1 / 2
      && overprinted .group true 1 true true 0 (1 / 2) 0 == 0
  -- Mixing-level overprinting blending function.
  let cmykSpot : Mixing := { space := .cmyk, inks := ["Gold"] }
  let rgbMix : Mixing := { space := .rgb }
  let blendOk :=
    overprinting cmykSpot .directCmyk 1 [1, 0, 1 / 2, 1 / 4, 3 / 4] [0, 1, 0, 0, 0] == [1, 1, 1 / 2, 1 / 4, 3 / 4]
      && overprinting cmykSpot .directCmyk 0 [1, 0, 1 / 2, 1 / 4, 3 / 4] [0, 1, 0, 0, 0] == [0, 1, 0, 0, 3 / 4]
      && overprinting cmykSpot (.spots [4]) 0 [1, 0, 1 / 2, 1 / 4, 3 / 4] [0, 0, 0, 0, 1 / 5] == [1, 0, 1 / 2, 1 / 4, 1 / 5]
      && overprinting rgbMix .process 0 [1 / 2, 1 / 4, 3 / 4] [1, 0, 0] == [1, 0, 0]
  -- End-to-end Render.pageAt comparing OPM 0 vs OPM 1 on a CMYK device with a Gold spot ink.
  let target : Target := { device := profileDevice .cmyk true ["Gold"], place }
  let rect : Raster.Path := (Rectangle.mk 0 0 10 10).path {}
  let lookBase : Look := { clip := [(.nonzero, rect)] }
  let render (mode : Int) : Option (List Rat) :=
    let spotLayer : Layer := .object (.fill (.ofFill .nonzero rect)) (.color (.separation "Gold" .cmyk (.exponential [(0, 1)] none [0, 0, 0, 0] [0, 0, 0, 1] 1)) [3 / 4])
      { toLook := lookBase } none
    let bgLayer : Layer := .object (.fill (.ofFill .nonzero rect)) (.color .cmyk [1, 0, 1 / 2, 1 / 4])
      { toLook := { lookBase with overprint := true, overprintMode := 0 } } none
    let fgLayer : Layer := .object (.fill (.ofFill .nonzero rect)) (.color .cmyk [0, 1, 0, 0])
      { toLook := { lookBase with overprint := true, overprintMode := mode } } none
    (Render.pageAt target [0, 0, 0, 0, 0] false (some .cmyk) [spotLayer, bgLayer, fgLayer] ⟨5, 5⟩).toOption
  let e2eOk :=
    render 1 == some [1, 1, 1 / 2, 1 / 4, 3 / 4]
      && render 0 == some [0, 1, 0, 0, 3 / 4]
  stateOk && rulesOk && blendOk && e2eOk

/-! ## Color spaces and profiles -/

private def iccHeader (version : UInt8) (deviceClass colorSpace : String) (tag : UInt8 := 0x00) : ByteArray :=
  let bytes := [tag] ++ List.replicate 7 0 ++ [version, 0, 0, 0]
    ++ deviceClass.toUTF8.toList ++ colorSpace.toUTF8.toList ++ List.replicate 4 0
  ⟨bytes.toArray⟩

private def color_spaces_and_profiles_cases : Bool :=
  let dev := profileDevice
  -- ICCBased: header inspection, canBlend, Alternate fallback (device & CIE), and recognized profile path.
  let iccOk :=
    ColorSpace.iccComponents? (iccHeader 2 "mntr" "GRAY") == some 1
      && ColorSpace.iccComponents? (iccHeader 4 "mntr" "RGB ") == some 3
      && ColorSpace.iccComponents? (iccHeader 4 "prtr" "CMYK") == some 4
      && ColorSpace.iccComponents? (iccHeader 2 "spac" "Lab ") == some 3
      && [1, 2, 3, 4, 5, 6].map (fun version => ColorSpace.iccComponents? (iccHeader version "mntr" "RGB ")) == [some 3, some 3, some 3, some 3, some 3, none]
      && ColorSpace.iccComponents? (iccHeader 4 "zzzz" "RGB ") == none
      && (ColorSpace.icc (iccHeader 4 "mntr" "RGB ") .rgb [(0, 1), (0, 1), (0, 1)]).canBlend == true
      && (ColorSpace.icc (iccHeader 4 "spac" "Lab ") .rgb [(0, 100), (-128, 127), (-128, 127)]).canBlend == false
      && match ColorSpace.read place [] (.array [.name "ICCBased",
            .stream [("N", .integer 3)] (iccHeader 4 "mntr" "RGB " 0x00)]),
           ColorSpace.read place [] (.array [.name "ICCBased",
            .stream [("N", .integer 3), ("Alternate", .array [.name "CalGray",
              .dictionary [("WhitePoint", nums [white.x, white.y, white.z]), ("BlackPoint", nums [0, 0, 0]), ("Gamma", .integer 2)]])]
            (iccHeader 4 "mntr" "RGB " 0x00)]),
           ColorSpace.read place [] (.array [.name "ICCBased",
            .stream [("N", .integer 3), ("Alternate", .name "DeviceRGB"), ("Range", ints [0, 1, 0, 1, 0, 1])]
            (iccHeader 4 "mntr" "RGB " 0x42)]),
           ColorSpace.read place [] (.array [.name "ICCBased",
            .stream [("N", .integer 1)] (iccHeader 2 "mntr" "GRAY")]),
           ColorSpace.read place [] (.array [.name "ICCBased",
            .stream [("N", .integer 4)] (iccHeader 2 "prtr" "CMYK")]) with
         | .ok fallbackRgb, .error _, .ok activeIcc, .ok defaultGray, .ok defaultCmyk =>
           (dev.convert {} .rgb fallbackRgb [1 / 4, 1 / 2, 3 / 4]).toOption == some [1 / 4, 1 / 2, 3 / 4]
             && (dev.convert {} .rgb activeIcc [1 / 2, 1 / 4, 1]).toOption == some [1 / 4, 1 / 8, 1 / 2]
             && (dev.convert {} .rgb defaultGray [1 / 2]).toOption == some [1 / 2, 1 / 2, 1 / 2]
             && (dev.convert {} .rgb defaultCmyk [0, 1 / 2, 1, 0]).toOption == some [1, 1 / 2, 0]
         | _, _, _, _, _ => false
  -- CalGray fallback inside ICCBased (N = 1).
  let iccCalGrayOk := match ColorSpace.read place [] (.array [.name "ICCBased",
      .stream [("N", .integer 1), ("Alternate", .array [.name "CalGray",
        .dictionary [("WhitePoint", nums [white.x, white.y, white.z]), ("BlackPoint", nums [0, 0, 0]), ("Gamma", .integer 2)]])]
      (iccHeader 2 "mntr" "GRAY" 0x00)]) with
    | .ok cs => (dev.convert {} .rgb cs [1 / 2]).toOption == some [19 / 80, 1 / 4, 109 / 400]
    | .error _ => false
  -- CalGray: read, light?, clamping, rejection.
  let calGrayOk := match ColorSpace.read place [] (.array [.name "CalGray",
      .dictionary [("WhitePoint", nums [white.x, white.y, white.z]), ("BlackPoint", nums [0, 0, 0]), ("Gamma", .integer 2)]]) with
    | .ok cs =>
      (cs.light? [1 / 2]).toOption == some (some ⟨19 / 80, 1 / 4, 109 / 400⟩)
        && (cs.light? [2]).toOption == some (some white)
        && (cs.light? [-1]).toOption == some (some black)
        && (dev.convert {} .rgb cs [1 / 2]).toOption == some [19 / 80, 1 / 4, 109 / 400]
        && (ColorSpace.read place [] (.array [.name "CalGray",
            .dictionary [("WhitePoint", nums [1, 1, 1]), ("BlackPoint", nums [0, 0, 0]), ("Gamma", .integer 0)]])).isOk == false
    | .error _ => false
  -- CalRGB: read, light? with distinct gammas & matrix, ofChromaticities round-trip.
  let (cw, c1, c2, c3) := ColorSpace.ofChromaticities (64 / 100, 33 / 100) (30 / 100, 60 / 100) (15 / 100, 6 / 100) (3127 / 10000, 3290 / 10000)
  let calRgbOk := match ColorSpace.read place [] (.array [.name "CalRGB",
      .dictionary [("WhitePoint", nums [1, 1, 1]), ("BlackPoint", nums [0, 0, 0]),
        ("Gamma", ints [1, 2, 1]), ("Matrix", ints [1, 0, 0, 0, 1, 0, 0, 0, 1])]]) with
    | .ok cs =>
      (cs.light? [1 / 2, 1 / 2, 1 / 4]).toOption == some (some ⟨1 / 2, 1 / 4, 1 / 4⟩)
        && (dev.convert {} .rgb cs [1 / 2, 1 / 2, 1 / 4]).toOption == some [1 / 2, 1 / 4, 1 / 4]
        && c1.x + c2.x + c3.x == cw.x && c1.y + c2.y + c3.y == cw.y && c1.z + c2.z + c3.z == cw.z
    | .error _ => false
  -- Lab: cubic & linear branches, chromaticity shift, clamping, initial, canBlend.
  let labOk := match ColorSpace.read place [] (.array [.name "Lab",
      .dictionary [("WhitePoint", nums [white.x, white.y, white.z]), ("BlackPoint", nums [0, 0, 0]),
        ("Range", ints [-100, 100, -100, 100])]]) with
    | .ok cs =>
      -- At L = 1, m = 17/116 < 6/29 hits the linear branch of labCurve with a non-zero value.
      let low : Rat := 27 / 24389
      cs.canBlend == false
        && (cs.light? [100, 0, 0]).toOption == some (some white)
        && (cs.light? [0, 0, 0]).toOption == some (some black)
        && (cs.light? [1, 0, 0]).toOption == some (some ⟨white.x * low, white.y * low, white.z * low⟩)
        && (cs.light? [50, 25, -40]).toOption != (cs.light? [50, 0, 0]).toOption
        && cs.nearest [150, -120, 130] == [100, -100, 100]
        && cs.initial == [0, 0, 0]
    | .error _ => false
  -- Indexed: stream table, rounding & clamping, resolved through a CalGray base.
  let indexedOk := match ColorSpace.read place [] (.array [.name "Indexed",
      .array [.name "CalGray", .dictionary [("WhitePoint", nums [white.x, white.y, white.z]), ("BlackPoint", nums [0, 0, 0]), ("Gamma", .integer 2)]],
      .integer 2, .stream [] ⟨#[0, 128, 255]⟩]) with
    | .ok cs =>
      let resolvedOk := match (cs.resolved [2]).toOption with
        | some (.calGray w b g, [1]) => w == white && b == black && g == 2
        | _ => false
      cs.nearest [6 / 10] == [1] && cs.nearest [14 / 10] == [1] && cs.nearest [9] == [2]
        && resolvedOk
        && (dev.convert {} .rgb cs [2]).toOption == some [white.x, white.y, white.z]
    | .error _ => false
  -- Separation: tint resolution, "All", "None".
  let sepOk := match ColorSpace.read place [] (.array [.name "Separation", .name "Spot", .name "DeviceRGB", expFn [1, 1, 1] [1, 0, 0]]) with
    | .ok cs =>
      let spotOk := match (cs.resolved [1 / 2]).toOption with
        | some (.rgb, [1, r, g]) => r == 1 / 2 && g == 1 / 2
        | _ => false
      let allOk := match ((ColorSpace.separation "All" .rgb (.exponential [(0, 1)] none [1, 1, 1] [0, 0, 0] 1)).resolved [1 / 4]).toOption with
        | some (.rgb, color) => color == [3 / 4, 3 / 4, 3 / 4]
        | _ => false
      cs.initial == [1] && cs.isInvisible == false && spotOk && allOk
        && (ColorSpace.separation "None" .rgb (.exponential [(0, 1)] none [1, 1, 1] [0, 0, 0] 1)).isInvisible == true
    | .error _ => false
  -- DeviceN: plain, NChannel, all-None invisible, Inks.read.
  let devNOk := match ColorSpace.read place [] (.array [.name "DeviceN", .array [.name "Cyan", .name "Gold"], .name "DeviceRGB",
      .stream [("FunctionType", .integer 4), ("Domain", ints [0, 1, 0, 1]), ("Range", ints [0, 1, 0, 1, 0, 1])]
        "{ 1 index 1 index add 2 div }".toUTF8,
      .dictionary [("Subtype", .name "NChannel"),
        ("Process", .dictionary [("ColorSpace", .name "DeviceCMYK"),
          ("Components", .array [.name "Cyan", .name "Magenta", .name "Yellow", .name "Black"])]),
        ("Colorants", .dictionary [("Gold", .array [.name "Separation", .name "Gold", .name "DeviceRGB", expFn [1, 1, 1] [1, 1, 0]])]),
        ("MixingHints", .dictionary [("Solidities", .dictionary [("Gold", .real (1 / 2))]),
          ("PrintingOrder", .array [.name "Cyan", .name "Gold"]),
          ("DotGain", .dictionary [("Gold", expFn [0] [1])])])]]) with
    | .ok (.deviceN names alt tint attrs) =>
      let inksRes := Inks.read place [] attrs
      let ctx : InkContext := { device := profileDevice .cmyk true ["Gold"], place, mixing := { space := .cmyk, inks := ["Gold"] }, state := {} }
      let inkColor := (ctx.colorOf (.deviceN names alt tint attrs) [1 / 4, 3 / 4]).toOption
      let allNone := (ColorSpace.deviceN ["None", "None"] .gray (.exponential [(0, 1), (0, 1)] none [0] [1] 1) []).isInvisible
      allNone && inkColor == some ([1 / 4, 0, 0, 0, 3 / 4], some [0, 4])
        && match inksRes with
           | .ok inks =>
             let processOk := match inks.process with
               | some (.cmyk, comps) => comps == ["Cyan", "Magenta", "Yellow", "Black"]
               | _ => false
             inks.isNChannel == true && processOk
               && (inks.colorants.lookup "Gold").isSome
               && inks.solidities == [("Gold", 1 / 2)]
               && inks.order == ["Cyan", "Gold"]
               && (inks.dotGains.lookup "Gold").isSome
           | .error _ => false
    | _ => false
  iccOk && iccCalGrayOk && calGrayOk && calRgbOk && labOk && indexedOk && sepOk && devNOk

/-! ## All 16 blend modes (tables 134 and 135) -/

private def blend_modes_cases : Bool :=
  -- Name parsing and ofNames fallback.
  let namesOk :=
    BlendMode.of? "Normal" == some .normal && BlendMode.of? "Compatible" == some .normal
      && BlendMode.of? "Multiply" == some .multiply && BlendMode.of? "Screen" == some .screen
      && BlendMode.of? "Overlay" == some .overlay && BlendMode.of? "Darken" == some .darken
      && BlendMode.of? "Lighten" == some .lighten && BlendMode.of? "ColorDodge" == some .colorDodge
      && BlendMode.of? "ColorBurn" == some .colorBurn && BlendMode.of? "HardLight" == some .hardLight
      && BlendMode.of? "SoftLight" == some .softLight && BlendMode.of? "Difference" == some .difference
      && BlendMode.of? "Exclusion" == some .exclusion && BlendMode.of? "Hue" == some .hue
      && BlendMode.of? "Saturation" == some .saturation && BlendMode.of? "Color" == some .color
      && BlendMode.of? "Luminosity" == some .luminosity && BlendMode.of? "Unknown" == none
      && BlendMode.ofNames ["Unknown", "HardLight", "Multiply"] == .hardLight
      && BlendMode.ofNames ["Unknown"] == .normal
  -- preservesWhite across all 16 modes.
  let whiteOk :=
    (([.normal, .multiply, .screen, .overlay, .darken, .lighten, .colorDodge, .colorBurn, .hardLight, .softLight] : List BlendMode).all
        (·.preservesWhite))
      && (([.difference, .exclusion, .hue, .saturation, .color, .luminosity] : List BlendMode).all (!·.preservesWhite))
  -- All 12 separable modes, hitting every branch.
  let sepOk :=
    BlendMode.normal.blend false [1 / 4, 1 / 2, 3 / 4] [1, 0, 1 / 2] == [1, 0, 1 / 2]
      && BlendMode.multiply.blend false [1 / 2, 3 / 4, 1] [1 / 2, 0, 1 / 4] == [1 / 4, 0, 1 / 4]
      && BlendMode.screen.blend false [1 / 2, 0, 1] [1 / 2, 1 / 4, 1 / 4] == [3 / 4, 1 / 4, 1]
      -- Overlay: hardLight s b (first branch b ≤ 1/2, second b > 1/2).
      && BlendMode.overlay.blend false [1 / 4, 3 / 4, 1 / 2] [1 / 2, 1 / 2, 1 / 2] == [1 / 4, 3 / 4, 1 / 2]
      && BlendMode.overlay.blend false [1 / 4, 3 / 4, 0] [3 / 4, 1 / 4, 1] == [3 / 8, 5 / 8, 0]
      && BlendMode.darken.blend false [1 / 4, 3 / 4, 1 / 2] [1 / 2, 1 / 4, 1 / 2] == [1 / 4, 1 / 4, 1 / 2]
      && BlendMode.lighten.blend false [1 / 4, 3 / 4, 1 / 2] [1 / 2, 1 / 4, 1 / 2] == [1 / 2, 3 / 4, 1 / 2]
      -- ColorDodge: b=0, 1-s ≤ b, normal.
      && BlendMode.colorDodge.blend false [0, 3 / 4, 1 / 4] [1 / 2, 1 / 2, 1 / 2] == [0, 1, 1 / 2]
      -- ColorBurn: b=1, s ≤ 1-b, normal.
      && BlendMode.colorBurn.blend false [1, 1 / 4, 3 / 4] [1 / 2, 1 / 2, 1 / 2] == [1, 0, 1 / 2]
      -- HardLight: s ≤ 1/2 and s > 1/2.
      && BlendMode.hardLight.blend false [1 / 2, 1 / 2, 1 / 4] [1 / 4, 3 / 4, 1] == [1 / 4, 3 / 4, 1]
      -- SoftLight: s ≤ 1/2, s > 1/2 & b ≤ 1/4, s > 1/2 & b > 1/4 (9/16 has exact root 3/4).
      && BlendMode.softLight.blend false [1 / 2, 1 / 4, 9 / 16] [1 / 4, 3 / 4, 1] == [3 / 8, 3 / 8, 3 / 4]
      && BlendMode.softLight.component (1 / 8) 1 == 11 / 32
      -- Difference: both b ≤ s and s < b.
      && BlendMode.difference.blend false [1 / 4, 3 / 4, 1 / 2] [3 / 4, 1 / 4, 1 / 2] == [1 / 2, 1 / 2, 0]
      && BlendMode.exclusion.blend false [1 / 2, 1, 0] [1 / 2, 1, 1] == [1 / 2, 0, 1]
  -- All 4 non-separable modes on RGB (exact expected values, plus both clipping branches), grayscale, and CMYK.
  let b1 : List Rat := [1 / 2, 1 / 2, 1 / 2]
  let s1 : List Rat := [1, 0, 0]
  -- s1 has lum = 3/10, sat = 1; b1 has lum = 1/2, sat = 0.
  -- color(b1, s1) = setLum(s1, 1/2) = [6/5, 1/5, 1/5] clipped at >1 with l=1/2, x=6/5 => [1, 2/7, 2/7].
  let hueSatColorLumOk :=
    BlendMode.color.blend false b1 s1 == [1, 2 / 7, 2 / 7]
      && BlendMode.hue.blend false b1 s1 == [1 / 2, 1 / 2, 1 / 2]
      && BlendMode.saturation.blend false [1 / 2, 1 / 4, 1 / 4] [1, 0, 0] == [1, 1 / 28, 1 / 28]
      && BlendMode.hue.blend false [1 / 4, 1 / 2, 3 / 4] [1, 0, 0] == [321 / 400, 121 / 400, 121 / 400]
      -- luminosity hits both clipping branches: 1 < x and n < 0.
      && BlendMode.luminosity.blend false [1, 0, 0] [0, 1, 0] == [1, 29 / 70, 29 / 70]
      && BlendMode.luminosity.blend false [0, 1, 0] [1, 0, 0] == [0, 30 / 59, 0]
      -- Grayscale non-separable.
      && BlendMode.luminosity.blend false [1 / 4] [3 / 4] == [3 / 4]
      && BlendMode.color.blend false [1 / 4] [3 / 4] == [1 / 4]
      -- CMYK non-separable: luminosity takes source k', others keep backdrop k.
      && (BlendMode.luminosity.blend true [0, 1, 1, 1 / 4] [1, 0, 1, 3 / 4]).getD 3 0 == 3 / 4
      && (BlendMode.color.blend true [0, 1, 1, 1 / 4] [1, 0, 1, 3 / 4]).getD 3 0 == 1 / 4
      && (BlendMode.hue.blend true [0, 1, 1, 1 / 4] [1, 0, 1, 3 / 4]).getD 3 0 == 1 / 4
      && (BlendMode.saturation.blend true [0, 1, 1, 1 / 4] [1, 0, 1, 3 / 4]).getD 3 0 == 1 / 4
  -- blendingWith on CMYK + spot ink: preservesWhite modes blend spot ink with the mode, others use Normal on the spot ink.
  let mix : Mixing := { space := .cmyk, inks := ["Gold"] }
  let spotBlendOk :=
    blendingWith mix .multiply [0, 0, 0, 0, 1 / 2] [0, 0, 0, 0, 1 / 2] == [0, 0, 0, 0, 3 / 4]
      && blendingWith mix .difference [0, 0, 0, 0, 1 / 2] [0, 0, 0, 0, 1 / 4] == [1, 1, 1, 1, 1 / 4]
  namesOk && whiteOk && sepOk && hueSatColorLumOk && spotBlendOk

/-- spec 070 FR13: shadings of types 1 and 4 to 7, ICC profiles and color spaces, overprinting (`OP`, `op`, `OPM`), and all 16 blend modes. -/
def color_spaces_shadings_transparency_cases : Bool :=
  shading_type_1_cases
    && shading_type_4_cases
    && shading_type_5_cases
    && shading_type_6_cases
    && shading_type_7_cases
    && overprinting_cases
    && color_spaces_and_profiles_cases
    && blend_modes_cases

#guard color_spaces_shadings_transparency_cases

end Pdf.ShadingColorTest
