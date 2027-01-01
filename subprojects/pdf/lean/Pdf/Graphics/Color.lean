import Pdf.Function.Evaluation
import Pdf.Gen.Data.Graphics
import Pdf.Gen.Graphics

/-!
# Color spaces (ISO 32000-2, 8.6)

A color is some numbers in a color space, which says what they mean (0xf8341bc1). The families of spaces are those of a device (8.6.4:
0x6933b201), those that follow from what people see (8.6.5: 0xa95c9306, 0xe094d7d1), and special ones on top of another space (8.6.6).
Spaces of one family differ in their parameters (0x10b46edd). What a device makes of a color is clause 10 (0x6afde79e).
-/

namespace Pdf

/-- A color by the light that it is, in the space XYZ of CIE 1931. -/
structure Xyz where
  x : Rat
  y : Rat
  z : Rat
deriving Repr, DecidableEq, Inhabited

inductive ColorSpace where
  /-- `DeviceGray`: from 0, black, to 1, white (8.6.2, 0xd7ce2581; 8.6.4.2, 0x7c958591). -/
  | gray
  /-- `DeviceRGB`: how much red, green and blue light, each from 0 to 1 (8.6.4.3: 0x4d2da917, 0x0265b0ac). -/
  | rgb
  /-- `DeviceCMYK`: how much cyan, magenta, yellow and black ink, each from 0 to 1 (8.6.4.4: 0xb8654c69, 0xa45a1052). -/
  | cmyk
  | calGray (white black : Xyz) (gamma : Rat)
  /-- `matrix` has what each of the three components gives. -/
  | calRgb (white black : Xyz) (gammas : Rat × Rat × Rat) (matrix : Xyz × Xyz × Xyz)
  | lab (white black : Xyz) (a b : Range)
  /-- A profile of the International Color Consortium (8.6.5.5: 0x5128190d, 0x3a683363), and the space to use where it can't be
  understood. -/
  | icc (profile : ByteArray) (alternate : ColorSpace) (ranges : List Range)
  /-- A table of colors in another space (8.6.6.3: 0x855ece26, 0xf1aec6e9). -/
  | indexed (base : ColorSpace) (last : Nat) (table : ByteArray)
  /-- One ink (8.6.6.4), and how its color comes out in another space. -/
  | separation (name : String) (alternate : ColorSpace) (tint : Function)
  /-- Several of them (8.6.6.5: 0xf5736fd9), with what else is known of them. -/
  | deviceN (names : List String) (alternate : ColorSpace) (tint : Function) (attributes : Dictionary)
  /-- Patterns in the place of colors (8.7.1: 0x32b6f6fd, 0x282546ef), and for those without a color of their own the space of that
  (8.7.3.3, 0x02ff8223). -/
  | pattern (underlying : Option ColorSpace)
deriving Inhabited

namespace ColorSpace

/-- From the least to the greatest value of a component that is a part of a whole. -/
def unit : Range := (0, 1)

/-- The values that each component can have, and with that how many components a space has. -/
def ranges : ColorSpace → List Range
  | gray | calGray .. | separation .. => [unit]
  | rgb | calRgb .. => [unit, unit, unit]
  | cmyk => [unit, unit, unit, unit]
  -- 8.6.5.4, 0xc278291d; table 64, 0xc6ccd969
  | lab _ _ a b => [(0, 100), a, b]
  | icc _ _ ranges => ranges
  | indexed _ last _ => [(0, last)]
  | deviceN names .. => names.map fun _ => unit
  | pattern underlying => match underlying with
    | some space => space.ranges
    | none => []

/-- How many numbers a color has (table 73: 0xf24a1a02, 0x68e150ac, 0xcb4637f1; 8.6.3, 0xefdddc9c; 8.6.5.1, 0x417701a4; 8.6.5.2,
0xfc2eedfc). -/
def size (space : ColorSpace) : Nat := space.ranges.length

/-- A color with numbers that its space can have: one outside of its range becomes the nearest in it, and nobody says so (8.6.5.2,
0x4420fa4d; 8.6.5.3, 0x7c5b9720; 8.6.5.4 and table 64, 0xb5e65fcf; 8.6.5.6, 0x1675ee5c; 8.4.1, 0xb9636c0e). Where it is a place in a table
it is rounded before that (8.6.6.3, 0x98ab9f2f). -/
def nearest (space : ColorSpace) (color : List Rat) : List Rat :=
  let color := match space with
    | indexed .. => color.map fun x => ((x + 1 / 2).floor : Rat)
    | _ => color
  (space.ranges.zip color).map fun (range, x) => range.clip x

/-- The color that a space begins with when it is chosen (table 73, 0x7905c0d9): 0 for each component (0xe35fb74c, 0x55070c20; 8.6.4.2,
0xed73b70f; 8.6.4.3, 0x1d36e2b1; 8.6.6.3, 0xf859206d), or the nearest that there is (0xd62b1ca8; 8.6.5.1, 0x451b0552), but black for four
inks (0xd14be23a; 8.6.4.4, 0xae7fb1d6), and all of an ink that has a name (0x02ac8e9e; 8.6.6.4, 0x34cc5eb6; 8.6.6.5, 0xd90cdeb7). A pattern
space begins without any pattern (0x65aadab1). -/
def initial (space : ColorSpace) : List Rat :=
  match space with
  | cmyk => [0, 0, 0, 1]
  | separation .. | deviceN .. => space.ranges.map fun _ => 1
  | pattern _ => []
  | _ => space.nearest (space.ranges.map fun _ => 0)

/-- spec 070 FR13: the color that a gray, an RGB and a `Lab` space begin with: that of `Lab` is the nearest one to black that its ranges
have. -/
theorem initial_is_inside :
    (ColorSpace.gray.initial = [0]) ∧ (ColorSpace.rgb.initial = [0, 0, 0])
        ∧ (ColorSpace.lab default default (10, 20) (-5, 5)).initial = [0, 10, 0] := by
  decide +kernel

/-! ## Special spaces, by the ones below them -/

/-- The color of a place in a table (8.6.6.3: 0xecff79c9, 0xc73ff80f, 0x78a73888, 0x9ac653ac): a byte for each component, of which 0 is the
least value that there is and 255 the greatest (0xa9f0ae04, 0x0864e1c4). -/
def entryAt (base : ColorSpace) (table : ByteArray) (index : Nat) : List Rat :=
  base.ranges.mapIdx fun i range => Function.interpolate (((table[index * base.size + i]?).getD 0).toNat : Rat) (0, 255) range

/-- Whether painting in this space leaves nothing on the page: that of the ink `None` (8.6.6.4: 0x78ef6c56, 0xaff60378), or one with only
such inks (8.6.6.5: 0x6194fa15, 0xec48bdcd). -/
def isInvisible : ColorSpace → Bool
  | separation name .. => name == "None"
  | deviceN names .. => names.all (· == "None")
  | _ => false

/-- A color of a table as one of the space below that, and any other one as it is. That space has no table itself (`readFrom`), and can be one of inks. -/
def unindexed (space : ColorSpace) (color : List Rat) : ColorSpace × List Rat := match space with
  | indexed base last table => (base, base.entryAt table (((indexed base last table).nearest color).headD 0).floor.toNat)
  | space => (space, color)

/-- A color in a space of a device or of CIE: what a special space makes of it with its table or its function (8.6.6.4: 0xab9c670c,
0xae86626e, 0x7225547d, 0x3e0690d9, 0x653ec30a; 8.6.6.5: 0xee96645e, 0x2baf2468, 0x19dd9945, 0x07eed90b, 0x1fcf5542, 0x3642e305,
0xe05e95df). A screen has no ink, so an ink is always painted in its other space there (8.6.6.4), and so is `All` in both viewers
(`docs/spec-issues/pdf-inks-none-and-all.md`). -/
def resolved : ColorSpace → List Rat → Except FunctionFailure (ColorSpace × List Rat)
  | indexed base last table, color => base.resolved (base.entryAt table (((indexed base last table).nearest color).headD 0).floor.toNat)
  | separation _ alternate tint, color | deviceN _ alternate tint _, color => do
    alternate.resolved (alternate.nearest (← tint.values color))
  | pattern (some underlying), color => underlying.resolved color
  | space, color => .ok (space, color)

/-! ## From the spaces of CIE to light -/

/-- The function that undoes the root in `L*a*b*` (8.6.5.4, 0xda324ec8). -/
def labCurve (x : Rat) : Rat := if 6 / 29 ≤ x then x * x * x else 108 / 841 * (x - 4 / 29)

/-- The light of a color in a space of CIE. First its numbers are in their range, then each goes through a function, and what comes out
through a matrix (8.6.5.1: 0x92035c37, 0x855985a5; Figure 24 and Figure 25). `CalGray` and `CalRGB` do that once (8.6.5.2: 0xdf462cbf,
0x6cecf27a, 0xf374e486, 0x0d6b6d1b, 0xda79be7b; 8.6.5.3: 0x5c656642, 0x59b62b90, 0x9c3c8952, 0xfa38f367, 0x399d419c, 0x452791ef), and `Lab`
twice with numbers of its own (8.6.5.4: 0x8fb43534, 0xa4f049d0, 0xa9a6f721, 0x5aa05436). -/
def light? (space : ColorSpace) (color : List Rat) : Except FunctionFailure (Option Xyz) :=
  match space, space.nearest color with
  | calGray white _ gamma, [a] => do
    let a ← Function.power a gamma
    return some ⟨white.x * a, white.y * a, white.z * a⟩
  | calRgb _ _ (g₁, g₂, g₃) (first, second, third), [a, b, c] => do
    let (a, b, c) := (← Function.power a g₁, ← Function.power b g₂, ← Function.power c g₃)
    return some ⟨first.x * a + second.x * b + third.x * c, first.y * a + second.y * b + third.y * c,
        first.z * a + second.z * b + third.z * c⟩
  | lab white .., [l, a, b] =>
    let m := (l + 16) / 116
    .ok (some ⟨white.x * labCurve (m + a / 500), white.y * labCurve m, white.z * labCurve (m - b / 200)⟩)
  | _, _ => .ok none

/-- The matrix and the white point of a `CalRGB` space from the chromaticities of its three lights and of its white, which is the light of
the color `(r, g, b)` (8.6.5.3: 0x7d4139b6, 0xc2c5e7d7). The formula for the second light is printed with the wrong sign
(`docs/spec-issues/pdf-second-light.md`). -/
def ofChromaticities (red green blue white : Rat × Rat) (r g b : Rat := 1) : Xyz × (Xyz × Xyz × Xyz) :=
  let ((xr, yr), (xg, yg), (xb, yb), (xw, yw)) := (red, green, blue, white)
  let z := yw * ((xg - xb) * yr - (xr - xb) * yg + (xr - xg) * yb)
  let part (x y own : Rat) (sum : Rat) : Xyz := let y' := y / own * sum / z; ⟨y' * x / y, y', y' * ((1 - x) / y - 1)⟩
  let first := part xr yr r ((xg - xb) * yw - (xw - xb) * yg + (xw - xg) * yb)
  let second := part xg yg g ((xw - xb) * yr - (xr - xb) * yw + (xr - xw) * yb)
  let third := part xb yb b ((xr - xg) * yw - (xw - xg) * yr + (xw - xr) * yg)
  (⟨first.x * r + second.x * g + third.x * b, first.y * r + second.y * g + third.y * b, first.z * r + second.z * g + third.z * b⟩, first,
      second, third)

/-! ## Reading -/

/-- What a file has for a color space is none. -/
def wrong : Stop := .wrong ⟨0, .colorSpace⟩

def point? (place : Place) (object : Option Object) : Option Xyz :=
  match object.bind (Function.numbers? place) with
  | some [x, y, z] => some ⟨x, y, z⟩
  | _ => none

/-- The white and the black of a space of CIE (tables 62 to 64: 0xfa183abc, 0x7c997cc9, 0x95964543, 0x4b1e1e27, 0xdaa465b5): there is some
of each light in the white, 1 of the second, and the black has no less than none. -/
def whiteAndBlack (place : Place) (white black : Option Object) : Except Stop (Xyz × Xyz) :=
  match point? place white, point? place black with
  | some white, some black =>
    if 0 < white.x && white.y = 1 && 0 < white.z && 0 ≤ black.x && 0 ≤ black.y && 0 ≤ black.z then .ok (white, black) else .error wrong
  | _, _ => .error wrong

/-- How many components the colors of an ICC profile have, by its header (table 67: 0x3dfa0bf2, 0x87ef9e46), if it is of a class and a space that
tables 67 and 68 have (0xaaf94fea). -/
def iccChannels? (profile : ByteArray) : Option Nat := do
  let word (at' : Nat) := text (profile.extract at' (at' + 4)).toList
  let has (field value : String) := Gen.iccFields.any fun one => one.name == field && one.values.any (·.2 == value)
  guard (has "deviceClass" (word 12) && has "colorSpace" (word 16))
  match word 16 with
  | "GRAY" => some 1
  | "RGB " | "Lab " => some 3
  | "CMYK" => some 4
  | _ => none

/-- The same for a profile that the text asks for: one of version 2 or 4 (table 66: 0x5e6d1f3f; 0x1a25febc, 0x6c8165fe). Table 65: 0x0762bfa5,
0x87bad705. -/
def iccComponents? (profile : ByteArray) : Option Nat := do
  let (version, minor) := (← profile[8]?, ← profile[9]?)
  -- Both viewers also take those of the versions 1, 3 and 5.0 (`docs/open-points.md`).
  guard (Gen.iccVersions.any (·.number = version.toNat) || version = 1 || version = 3 || version = 5 && minor = 0)
  iccChannels? profile

/-- The values that the components of a profile's colors can have (table 68; table 65: 0x3b885a2c, 0xd612eddd), whatever `Range` says. -/
def iccRanges (profile : ByteArray) (size : Nat) : List Range :=
  if text (profile.extract 16 20).toList = "Lab " then [(0, 100), (-128, 127), (-128, 127)] else List.replicate size unit

/-- Whether a space can stand below a special one: only one of a device or of CIE can (8.6.6.4, 0x89a8fbd7; 8.6.6.5, 0x7b1442ce). -/
def isBasic : ColorSpace → Bool
  | indexed .. | separation .. | deviceN .. | pattern _ => false
  | _ => true

/-- The name of a space's family (8.6.3; table 61). -/
def family : ColorSpace → String
  | gray => "DeviceGray"
  | rgb => "DeviceRGB"
  | cmyk => "DeviceCMYK"
  | calGray .. => "CalGray"
  | calRgb .. => "CalRGB"
  | lab .. => "Lab"
  | icc .. => "ICCBased"
  | indexed .. => "Indexed"
  | separation .. => "Separation"
  | deviceN .. => "DeviceN"
  | pattern _ => "Pattern"

/-- Table 61 has the space among those of a device or of CIE, whose columns are known by the numbers of their heads, and not among the
special ones. -/
def IsBasic (space : ColorSpace) : Prop :=
  ∃ one ∈ Gen.colorSpaces, one.name = space.family ∧ (one.family = 0xcfe3f024 ∨ one.family = 0xceed3bd5)

/-- spec 070 FR13: which spaces are special is what table 61 says. -/
theorem isBasic_iff (space : ColorSpace) : space.isBasic = true ↔ space.IsBasic := by
  cases space <;> simp [isBasic, IsBasic, family, Gen.colorSpaces]

/-- The color space that an object names or describes: an array with the name of a family and its parameters (8.6.3: 0x4142d58d, 0xbf4095ba,
0xe78c0385; 8.6.5.1: 0x8cc93188, 0x1708e163; 8.6.6.3, 0x62812409; 8.6.6.4, 0x8a088b93; 8.6.6.5: 0xb55de41c, 0xbbc2e07b, 0x2ba199d0,
0x6b9a5501), or the name alone where there are none. `defaults` has the resources in which another space can stand in for one of a device,
wherever that is used (8.6.5.6: 0xb8e57c46, 0x720d6a63, 0xe7bd8a26, 0x6ce997b7): it takes the same numbers (0xe58926f0), so it has as many
of them, and is no table, no pattern and no `Lab` (0x8ed038ec, 0x68b2b8c7). Such a space that is itself on top of a device's has that one as
it is. -/
def readFrom (place : Place) (limits : Limits) : (depth : Nat) → (defaults : Dictionary) → (object : Object) → Except Stop ColorSpace
  | 0, _, _ => .error (.limit "color spaces in each other")
  | depth + 1, defaults, object => do
    let device (space : ColorSpace) (key : String) : Except Stop ColorSpace :=
      match place.find? defaults key with
      | none => .ok space
      | some object => do
        let other ← readFrom place limits depth [] object
        let isRight := other.size = space.size && match other with | lab .. | indexed .. | pattern _ => false | _ => true
        if isRight then .ok other else .error wrong
    let (family, parameters) : String × List Object ← match place.follow object with
      | .name name => pure (name, [])
      | .array (name :: parameters) => match place.follow name with
        | .name name => pure (name, parameters)
        | _ => throw wrong
      | _ => throw wrong
    -- What is named there is asked for, and not what stands in for it, which can be a space of inks (8.6.5.6, 0x8ed038ec).
    let alternate (object : Object) : Except Stop ColorSpace := do
      let space ← readFrom place limits depth [] object
      if space.isBasic then readFrom place limits depth defaults object else throw wrong
    match family, parameters with
    | "DeviceGray", [] => device .gray "DefaultGray"
    | "DeviceRGB", [] => device .rgb "DefaultRGB"
    | "DeviceCMYK", [] => device .cmyk "DefaultCMYK"
    -- 8.6.5.1, 0x41bceacf
    | "CalCMYK", _ => device .cmyk "DefaultCMYK"
    | "Pattern", [] => return .pattern none
    | "Pattern", [underlying] =>
      -- 8.7.3.3, 0x3f64012c
      match ← readFrom place limits depth defaults underlying with
      | .pattern _ => throw wrong
      | space => return .pattern (some space)
    | "CalGray", [parameters] =>
      let get := Gen.CalGray.get place (place.follow parameters).entries
      let (white, black) ← whiteAndBlack place (get Gen.CalGray.WhitePoint) (get Gen.CalGray.BlackPoint)
      match (get Gen.CalGray.Gamma).bind Object.number? with
      -- Table 62, 0xe37374e7
      | some gamma => if 0 < gamma then return .calGray white black gamma else throw wrong
      | none => throw wrong
    | "CalRGB", [parameters] =>
      let get := Gen.CalRgb.get place (place.follow parameters).entries
      let (white, black) ← whiteAndBlack place (get Gen.CalRgb.WhitePoint) (get Gen.CalRgb.BlackPoint)
      match (get Gen.CalRgb.Gamma).bind (Function.numbers? place), (get Gen.CalRgb.Matrix).bind (Function.numbers? place) with
      | some [g₁, g₂, g₃], some [xa, ya, za, xb, yb, zb, xc, yc, zc] =>
        if 0 < g₁ && 0 < g₂ && 0 < g₃ then return .calRgb white black (g₁, g₂, g₃) (⟨xa, ya, za⟩, ⟨xb, yb, zb⟩, ⟨xc, yc, zc⟩)
        else throw wrong
      | _, _ => throw wrong
    | "Lab", [parameters] =>
      let get := Gen.Lab.get place (place.follow parameters).entries
      let (white, black) ← whiteAndBlack place (get Gen.Lab.WhitePoint) (get Gen.Lab.BlackPoint)
      match (get Gen.Lab.Range).bind (Function.ranges? place) with
      | some [a, b] => if a.1 ≤ a.2 && b.1 ≤ b.2 then return .lab white black a b else throw wrong
      | _ => throw wrong
    | "ICCBased", [stream] =>
      -- 0xcab34016, 0xbf47c6fa, 0x0f7c4291
      let .stream entries data := place.follow stream | throw wrong
      let get := Gen.IccProfile.get place entries
      let some (.integer n) := get Gen.IccProfile.N | throw wrong
      let own : List Range := List.replicate n.toNat unit
      let some ranges := (match get Gen.IccProfile.Range with
        | some object => Function.ranges? place object
        | none => some own) | throw wrong
      -- Table 65: 0x0c467dea, 0x3a00ba52, 0x722b9c10, 0x7d5cbe23. A space on top of another device's is not meant here.
      let other ← match get Gen.IccProfile.Alternate, n with
        | some object, _ => readFrom place limits depth [] object
        | none, 1 => pure .gray
        | none, 3 => pure .rgb
        | none, 4 => pure .cmyk
        | none, _ => throw wrong
      if ranges.length ≠ n.toNat || other.size ≠ n.toNat || other matches .pattern _ then throw wrong
      let profile ← decoded place entries data limits
      -- Table 65: 0x0762bfa5, 0xd612eddd: a profile with other components is none for this space, and its own ranges are those that count.
      return .icc profile other (if iccComponents? profile = some n.toNat then iccRanges profile n.toNat else ranges)
    | "Indexed", [base, last, table] =>
      let base ← readFrom place limits depth defaults base
      -- 0x8ee2cb22, 0x96d1aa2c, 0xca4bd3e2, 0xdc6c5c12; 7.4.9, 0x69b8f822
      let .integer last := place.follow last | throw wrong
      let table ← match place.follow table with
        -- 0xc9f37bcc
        | .string bytes => pure bytes
        | .stream entries data => decoded place entries data limits
        | _ => throw wrong
      let isRight := !(base matches .indexed .. | .pattern _) && 0 ≤ last && last ≤ 255
      -- 0x7e81fd75
      if isRight && base.size * (last.toNat + 1) ≤ table.size then return .indexed base last.toNat table else throw wrong
    | "Separation", [name, other, tint] =>
      -- 0xee0a3149
      let .name name := place.follow name | throw wrong
      let own : Except Stop ColorSpace := do
        let (other, tint) := (← alternate other, ← Function.read place tint limits)
        if tint.domain.length = 1 && tint.outputs? = some other.size then return .separation name other tint else throw wrong
      -- 0xe9b18d98: for these two nothing of both parameters counts.
      if name = "None" || name = "All" then
        return match own with
          | .ok own => own
          | .error _ => match alternate other with
            | .ok other => .separation name other (.exponential [unit] none (other.ranges.map fun _ => 0) (other.ranges.map fun _ => 1) 1)
            | .error _ => .separation name .gray (.exponential [unit] none [1] [0] 1)
      else own
    | "DeviceN", names :: other :: tint :: rest =>
      -- 0xb2715d19, 0xd788bc57, 0x2290e2dc
      let .array names := place.follow names | throw wrong
      let some names := (names.mapM fun name => match place.follow name with | .name name => some name | _ => none) | throw wrong
      let own := names.filter (· ≠ "None")
      let (other, tint) := (← alternate other, ← Function.read place tint limits)
      let attributes := (rest.head?.map fun object => (place.follow object).entries).getD []
      let isRight := !names.isEmpty && own.eraseDups = own && !names.contains "All" && tint.domain.length = names.length
          && tint.outputs? = some other.size
      if isRight && rest.length ≤ 1 then return .deviceN names other tint attributes else throw wrong
    | _, _ => throw wrong

/-- A color space outside of a content stream (8.6.3, 0x4b328bb2, 0x8e613c6d): its object is the space itself, and no name of a resource. -/
def read (place : Place) (resources : Dictionary) (object : Object) (limits : Limits := {}) : Except Stop ColorSpace :=
  readFrom place limits limits.depth resources object

/-- The operand of `CS` and `cs`, a name (8.6.3: 0xdb0a382b, 0x0c3620e4, 0x0126570c; table 73: 0x6362d41f, 0x7bcd02c7): four of them are the
spaces themselves and never resources (0x06a2f050), and any other one is a key among the resources (0x18ed7c89, 0xfaee159f). -/
def named (place : Place) (resources : Dictionary) (name : String) (limits : Limits := {}) : Except Stop ColorSpace :=
  if ["DeviceGray", "DeviceRGB", "DeviceCMYK", "Pattern"].contains name then read place resources (.name name) limits
  else match place.find? resources name with
    | some object => read place resources object limits
    | none => .error (.wrong ⟨0, .resource name⟩)

end ColorSpace

/-! ## What a space of several inks says of them (8.6.6.5) -/

/-- The attributes of a `DeviceN` space (table 70: 0x96380e5a). -/
structure Inks where
  /-- The space can be taken apart into its components (0x3dd11dcd, 0xf8bc88fe). -/
  isNChannel : Bool
  /-- The inks that have a space of their own (table 70: 0x973141d5, 0x32d6024f; 0x9e236ae0). -/
  colorants : List (String × ColorSpace)
  /-- The space whose components have these names here, in its order (table 71: 0x09375c0a, 0x72a16e53, 0xd6d06f68; 0x34f8f35a,
  0x44a3c7ca). -/
  process : Option (ColorSpace × List String)
  /-- How much each ink covers (table 72: 0xca589812, 0xf01207d6, 0x20564ff5, 0xe130f46a), in which order they are printed (0x3b6a973b), and
  how much their dots grow (0x3fb74ac5, 0x89f88f23, 0xca102a7c), for whoever mixes them (table 70, 0xc20627db). -/
  solidities : List (String × Rat)
  order : List String
  dotGains : List (String × Function)

/-- The attributes that a space has. An ink that the process space has is none of its own (0x67ea5ac3), and one that it does not have is
(0xfd020428). For `NChannel` each ink has to be described: no `None` is among them, those of a process are in `Process` and all others in
`Colorants` (8.6.6.5: 0x145c0f67, 0x987886c3, 0x2188b61b, 0xc4a42a65, 0xc9a73c76, 0x2840a575, 0xe44bdaf9), and the space that stands for all
of them is always there (0x79ee9699); table 72: 0x700bc420, 0x273e2d28. -/
def Inks.read (place : Place) (resources attributes : Dictionary) (limits : Limits := {}) : Except Stop Inks := do
  let get := Gen.DeviceNAttributes.get place attributes
  let entries (object : Option Object) := (object.map fun object => (place.follow object).entries).getD []
  let process ← match get Gen.DeviceNAttributes.Process with
    | none => pure none
    | some process =>
      let entries := (place.follow process).entries
      let some space := Gen.DeviceNProcess.get place entries Gen.DeviceNProcess.ColorSpace | throw ColorSpace.wrong
      let space ← ColorSpace.read place resources space limits
      let some (.array names) := Gen.DeviceNProcess.get place entries Gen.DeviceNProcess.Components | throw ColorSpace.wrong
      let names := names.filterMap fun name => match place.follow name with | .name name => some name | _ => none
      if space.isBasic && names.length = space.size then pure (some (space, names)) else throw ColorSpace.wrong
  let colorants ← (entries (get Gen.DeviceNAttributes.Colorants)).filterMapM fun (name, object) => do
    if process.any fun (_, names) => names.contains name then pure none
    else match ← ColorSpace.read place resources object limits with
      | space@(.separation own ..) => if own = name then pure (some (name, space)) else throw ColorSpace.wrong
      | _ => throw ColorSpace.wrong
  let hints := entries (get Gen.DeviceNAttributes.MixingHints)
  let gains ← (entries (Gen.DeviceNMixingHints.get place hints Gen.DeviceNMixingHints.DotGain)).mapM fun (name, object) =>
    return (name, ← Function.read place object limits)
  return {
    isNChannel := get Gen.DeviceNAttributes.Subtype == some (.name "NChannel"), colorants, process, dotGains := gains
    solidities := (entries (Gen.DeviceNMixingHints.get place hints Gen.DeviceNMixingHints.Solidities)).filterMap fun (name, object) =>
      (place.follow object).number?.map (name, ·)
    order := match Gen.DeviceNMixingHints.get place hints Gen.DeviceNMixingHints.PrintingOrder with
      | some (.array names) => names.filterMap fun name => match place.follow name with | .name name => some name | _ => none
      | _ => [] }

/-! ## How colors are to come out -/

/-- What of a color to keep where a device can't show it (8.6.5.8, table 69). Table 51, 0x70c5bc21. -/
inductive Intent where
  /-- The colors as they are, and the nearest that there is for all others (0x4c651dac, 0xe19b8fb9). -/
  | absolute
  /-- The same beside the white of what they are shown on (0x4c044caf, 0xa5bbd202). -/
  | relative
  /-- How strong they are (0xcfeca4d9). -/
  | saturation
  /-- How they look beside each other (0x6bef14e3, 0x603e5f35). -/
  | perceptual
deriving Repr, DecidableEq, Inhabited

/-- An intent by its name (0x0a56b0e7, 0xb96466ed). For a name that nobody knows it is the second one (0x5d877198). -/
def Intent.of : String → Intent
  | "AbsoluteColorimetric" => .absolute
  | "Saturation" => .saturation
  | "Perceptual" => .perceptual
  | _ => .relative

/-- Whether the darkest that a color can be is to become the darkest that a device has (8.6.5.9: 0x985c5ca6, 0x8521c474; table 57,
0x9c1a2939; table 51, 0xce7487a8): `none` where that is left to whoever shows it. It is not for colors as they are (0xfb55ad8e). -/
def blackPointCompensation (value : String) (intent : Intent) : Option Bool :=
  match value, intent with
  | _, .absolute => some false
  | "ON", _ => some true
  | "OFF", _ => some false
  | _, _ => none

end Pdf
