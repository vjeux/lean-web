import Raster.Color.Icc.Element

/-!
# From one device to another by their ICC profiles (ICC.1:2022, 6, 8.10 and Annexes A, D.6 and F; ICC.1:2001-04, 0.8, 6.3 and Annex A)

A profile goes from the numbers of its device to a connection space and back: to X, Y and Z under the light D50, where white is (0.9642, 1, 0.8249), or to L*, a* and b* of these. Two profiles together go from one device to another
(`convert?`).

Which of its tags does that depends on the rendering intent, and where a profile has several ways the text says which one counts (`Profile.way?`, 8.10.2): the tags with `float32Number`s first, then the tables for that intent, the
tables for the perceptual one, and last the curves with a matrix.
-/

namespace Raster.Icc

open Real (Interval)

/-- The four ways to bring the colors of one device to another that cannot show all of them (6.2, 7.2.15). -/
inductive Intent where
  | perceptual
  | relative
  | saturation
  | absolute
deriving Repr, DecidableEq, Inhabited

/-- By its number in the header (Table 23; version 2, Table 18). -/
def Intent.ofNumber? : Nat → Option Intent
  | 0 => some .perceptual
  | 1 => some .relative
  | 2 => some .saturation
  | 3 => some .absolute
  | _ => none

/-- Its number in the names of the tags with whole numbers: the two colorimetric ones have the same tag (9.1, Table 25). -/
def Intent.table : Intent → String
  | .perceptual => "0"
  | .relative | .absolute => "1"
  | .saturation => "2"

/-- And of those with `float32Number`s (9.2.9 to 9.2.12, 9.2.25 to 9.2.28). -/
def Intent.direct : Intent → String
  | .perceptual => "0"
  | .relative => "1"
  | .saturation => "2"
  | .absolute => "3"

/-! ## The connection space (6.3) -/

/-- X, Y and Z of its white, D50 (6.3.4.3, Table 14; version 2, A.1). -/
def white : Rat × Rat × Rat := (9642 / 10000, 1, 8249 / 10000)

/-- `f` of Annex A.3 and its inverse: a cube root, and for small numbers a line, which goes on below 0 (6.4). -/
def labOf (p : Nat) (x : Interval) : Option Interval :=
  let bend := Real.ofRat p (216 / 24389)
  let line (x : Interval) : Interval := ((Real.ofRat p (841 / 108)).mul x).add (Real.ofRat p (4 / 29))
  let root (x : Interval) : Option Interval := Coded.power p x (1 / 3)
  if bend.high < x.low then root x
  else if x.high ≤ bend.low then some (line x)
  else do return (line ⟨x.low, Real.least x.high bend.high⟩).hull (← root ⟨Real.greatest x.low bend.low, Real.greatest x.high bend.low⟩)

def ofLab (p : Nat) (x : Interval) : Interval :=
  let bend := Real.ofRat p (6 / 29)
  let line (x : Interval) : Interval := (x.sub (Real.ofRat p (4 / 29))).mul (Real.ofRat p (108 / 841))
  let cube (x : Interval) : Interval := ⟨x.low * x.low * x.low, x.high * x.high * x.high⟩
  if bend.high < x.low then cube x
  else if x.high ≤ bend.low then line x
  else (line ⟨x.low, Real.least x.high bend.high⟩).hull (cube ⟨Real.greatest x.low bend.low, Real.greatest x.high bend.low⟩)

/-- L*, a* and b* of X, Y and Z, by their share of white (Annex A.3, equations A.4 to A.12). -/
def toLab? (p : Nat) (color : Light) : Option Light := do
  let share (x : Interval) (w : Rat) : Interval := x.mul (Real.ofRat p (1 / w))
  let (x, y, z) := (← labOf p (share color.1 white.1), ← labOf p (share color.2.1 white.2.1), ← labOf p (share color.2.2 white.2.2))
  let n (k : Int) : Interval := .point (.ofInt k)
  return (((n 116).mul y).sub (n 16), (n 500).mul (x.sub y), (n 200).mul (y.sub z))

/-- And back. -/
def toXyz (p : Nat) (color : Light) : Light :=
  let of (q : Rat) := Real.ofRat p q
  let y := (color.1.add (of 16)).mul (of (1 / 116))
  let x := y.add (color.2.1.mul (of (1 / 500)))
  let z := y.sub (color.2.2.mul (of (1 / 200)))
  ((ofLab p x).mul (of white.1), (ofLab p y).mul (of white.2.1), (ofLab p z).mul (of white.2.2))

/-! ## Its numbers in a table (6.3.4.2) -/

/-- How a color of the connection space stands in a tag. -/
inductive Encoding where
  /-- X, Y and Z in `u1Fixed15Number`s, 1 in the middle (Table 11; version 2, Table 80). -/
  | xyz
  /-- L* up to 100, and a* and b* from -128 to 127 (Tables 12 and 13), in 8 bits for both versions. -/
  | lab
  /-- The same in `lut16Type` and `namedColor2Type`, where 100 and 127 are FF00h (Tables 42 and 43; version 2, Tables 81 and 82). -/
  | older
  /-- `float32Number`s, which are the values themselves. -/
  | real (isLab : Bool)
deriving DecidableEq

/-- How much 1 is of what stands there, and how much is added, for each of the three. -/
def Encoding.scales : Encoding → List (Rat × Rat)
  | .xyz => List.replicate 3 (65535 / 32768, 0)
  | .lab => [(100, 0), (255, -128), (255, -128)]
  | .older => [(65535 * 100 / 65280, 0), (65535 / 256, -128), (65535 / 256, -128)]
  | .real _ => List.replicate 3 (1, 0)

/-- Whether it is L*, a* and b*. -/
def Encoding.isLab : Encoding → Bool
  | .xyz => false
  | .lab | .older => true
  | .real isLab => isLab

/-- From the numbers of a tag to X, Y and Z. Above 100 no L* is right (Table 42), and it is cut. -/
def Encoding.decode (own : Encoding) (p : Nat) (color : List Interval) : Option Light := do
  let values := (own.scales.zip color).map fun ((scale, more), x) => ((x.mul (Real.ofRat p scale)).add (Real.ofRat p more)).round (p + 32)
  let [x, y, z] := values | none
  return if own.isLab then toXyz p (if own = .older then Curve.clip 0 100 p x else x, y, z) else (x, y, z)

/-- And back. What whole numbers have no place for is cut, each of the three by itself (6.3.4.1, 6.4). -/
def Encoding.encode (own : Encoding) (p : Nat) (color : Light) : Option (List Interval) := do
  let (x, y, z) ← if own.isLab then toLab? p color else some color
  let all := (own.scales.zip [x, y, z]).map fun ((scale, more), x) => ((x.sub (Real.ofRat p more)).mul (Real.ofRat p (1 / scale))).round (p + 32)
  return if own matches .real _ then all else all.map (Curve.clip 0 1 p)

/-! ## What a profile does (8.10) -/

/-- Where the numbers of a device go: to the connection space, or from it. -/
inductive Direction where
  | forward
  | backward
deriving Repr, DecidableEq

/-- How a profile goes one way. -/
inductive Way where
  /-- By steps, with the encoding of the connection space at its end, or at its beginning. -/
  | steps (all : List Element) (encoding : Encoding)
  /-- By a curve for each channel, and a matrix whose columns are X, Y and Z of each (Annex F.3). -/
  | columns (curves : List Curve) (toXyz : Matrix3)
  /-- By one curve: gray is a part of white (Annex F.2). In a connection space with L* it is that part of 100. -/
  | gray (curve : Curve) (isLab : Bool)
deriving DecidableEq

namespace Profile

/-- The bytes of a tag. -/
def dataOf (own : Profile) (tag : Tag) : ByteArray := own.data.extract tag.offset (tag.offset + tag.size)

/-- The steps of a tag with whole numbers, for this way. A table goes from a device to the connection space in `lutAToBType`, and the other way in `lutBToAType`; the two older types do both. -/
def stepsOf? (own : Profile) (tag : Tag) (direction : Direction) : Option (List Element × Encoding) := do
  let isLab := own.header.connection = code "Lab "
  let data := own.dataOf tag
  let type := characters (own.typeOf tag)
  let side : Encoding := if !isLab then .xyz else if type = "mft2" then .older else .lab
  -- The matrix of the older types is for X, Y and Z that go in, which a device can have too.
  let isXyz := (if direction = .forward then own.header.space else own.header.connection) = code "XYZ "
  let all ← if type = "mAB " || type = "mBA " then Element.newer? data (direction = .forward) else Element.older? data isXyz
  return (all, side)

def curve? (own : Profile) (name : String) : Option Curve := (own.tag? name).bind fun tag => (Curve.read? (own.dataOf tag) 0).map (·.1)

/-- The curves and the matrix, for three channels (Annex F.3; version 2, 6.3.1.2). -/
def columns? (own : Profile) : Option Way := do
  guard (channels? own.header.space = some 3 && own.header.connection = code "XYZ ")
  let (r, g, b) := (← own.point? "rXYZ", ← own.point? "gXYZ", ← own.point? "bXYZ")
  return .columns [← own.curve? "rTRC", ← own.curve? "gTRC", ← own.curve? "bTRC"] (Matrix3.flipped ⟨(r, g, b)⟩)

/-- The way that counts for an intent (8.10.2; version 2, 0.8): of the tags with `float32Number`s that of the intent, if all of its steps are known; the tables of the intent; those of the perceptual one; and at last the curves. A link between
two devices and an abstract profile have one tag each (8.10.3). -/
def way? (own : Profile) (direction : Direction) (intent : Intent) : Option Way :=
  let (direct, table) := if direction = .forward then ("D2B", "A2B") else ("B2D", "B2A")
  let isLab := own.header.connection = code "Lab "
  let single := own.isOf "link" || own.isOf "abst"
  let real? (name : String) : Option Way := (own.tag? name).bind fun tag => (Element.many? (own.dataOf tag)).map (.steps · (.real isLab))
  let whole? (name : String) : Option Way := (own.tag? name).bind fun tag => (own.stepsOf? tag direction).map fun (all, encoding) => .steps all encoding
  (real? (direct ++ if single then "0" else intent.direct)).or <|
  (if single then none else whole? (table ++ intent.table)).or <|
  (whole? (table ++ "0")).or <|
  if single then none
  else if own.header.space = code "GRAY" then (own.curve? "kTRC").map (.gray · isLab)
  else own.columns?

/-- X, Y and Z under D50 for the numbers of a device, 1 for the largest one. -/
def connected? (own : Profile) (p : Nat) (intent : Intent) (color : List Interval) : Option Light := do
  match ← own.way? .forward intent with
  | .steps all encoding => encoding.decode p (← Element.runAll p all color)
  | .columns curves matrix =>
    guard (color.length = 3)
    let [r, g, b] ← (curves.zip color).mapM fun (curve, x) => curve.at_ p x | none
    return Coding.times p matrix (r, g, b)
  | .gray curve isLab =>
    let [x] := color | none
    let y ← curve.at_ p x
    if isLab then return toXyz p (y.mul (.point (.ofInt 100)), .point 0, .point 0)
    return (y.mul (Real.ofRat p white.1), y.mul (Real.ofRat p white.2.1), y.mul (Real.ofRat p white.2.2))

/-- And the other way (Annex F.2, F.3): what is no color of the device is cut, each channel by itself. -/
def device? (own : Profile) (p : Nat) (intent : Intent) (color : Light) : Option (List Interval) := do
  match ← own.way? .backward intent with
  | .steps all encoding => Element.runAll p all (← encoding.encode p color)
  | .columns curves matrix =>
    let (r, g, b) := Coding.times p (← matrix.inverse?) color
    (curves.zip [r, g, b]).mapM fun (curve, x) => curve.inverse? p x
  | .gray curve isLab =>
    let y ← if isLab then (toLab? p color).map fun lab => lab.1.mul (Real.ofRat p (1 / 100)) else some color.2.1
    return [← curve.inverse? p y]

/-- The white of a medium under D50 (9.2.36; version 2, 6.4.25), by which the absolute intent differs from the relative one; white itself where a profile has none. -/
def mediaWhite (own : Profile) : Rat × Rat × Rat := (own.point? "wtpt").getD white

/-- Whether an intent has a transform of its own in this profile, so that the white of the medium isn't looked at (6.2.3). -/
def isDirect (own : Profile) (direction : Direction) : Bool :=
  match own.way? direction .absolute with
  | some (.steps _ (.real _)) => (own.tag? (if direction = .forward then "D2B3" else "B2D3")).isSome
  | _ => false

end Profile

/-- X, Y and Z of the darkest color that the perceptual intent of version 4 is made for (6.3.4.3, Table 16). In version 2 it is 0. -/
def darkest : Rat × Rat × Rat := (3357 / 1000000, 3479 / 1000000, 2869 / 1000000)

/-- Whether a profile has tables for the perceptual intent, and of which version they are. What a matrix says is no such transform (Table 25). -/
def Profile.perceptual? (own : Profile) (direction : Direction) (intent : Intent) : Option Nat :=
  let (direct, table) := if direction = .forward then ("D2B0", "A2B0") else ("B2D0", "B2A0")
  if intent = .perceptual && ((own.tag? direct).isSome || (own.tag? table).isSome) then some own.header.major else none

/-- The numbers of the connection space from tables of one version as those of the other one have them, white staying white (6.3.4.3). -/
def blackScaled (p : Nat) (from_ to : Option Nat) (color : Light) : Light :=
  let old (version : Nat) : Bool := version ≤ 2
  let change (x : Interval) (black white : Rat) : Interval := match from_.map old, to.map old with
    | some true, some false => (x.mul (Real.ofRat p (1 - black / white))).add (Real.ofRat p black)
    | some false, some true => (x.sub (Real.ofRat p black)).mul (Real.ofRat p (1 / (1 - black / white)))
    | _, _ => x
  (change color.1 darkest.1 white.1, change color.2.1 darkest.2.1 white.2.1, change color.2.2 darkest.2.2 white.2.2)

/-- From the numbers of one device to those of another, each between 0 and 1. For the absolute intent X, Y and Z are first what the medium of the first one has, and then what they are for that of the second one (6.3.2.2, equations 1 to 6; version 2,
A.3.1.4). -/
def convert? (from_ to : Profile) (intent : Intent) (color : List Rat) (digits : Nat := 48) : Option (List Interval) := do
  let p := digits
  let (x, y, z) ← from_.connected? p intent (color.map (Real.ofRat p))
  if intent ≠ .absolute then return ← to.device? p intent (blackScaled p (from_.perceptual? .forward intent) (to.perceptual? .backward intent) (x, y, z))
  let scaled (x : Interval) (q : Rat) : Interval := (x.mul (Real.ofRat p q)).round (p + 32)
  let whole (m : Rat × Rat × Rat) : Rat × Rat × Rat := (m.1 / white.1, m.2.1 / white.2.1, m.2.2 / white.2.2)
  let a := if from_.isDirect .forward then (1, 1, 1) else whole from_.mediaWhite
  let b := if to.isDirect .backward then (1, 1, 1) else whole to.mediaWhite
  guard (b.1 ≠ 0 && b.2.1 ≠ 0 && b.2.2 ≠ 0)
  to.device? p intent (scaled x (a.1 / b.1), scaled y (a.2.1 / b.2.1), scaled z (a.2.2 / b.2.2))

/-- What a link makes of the numbers of its first device (8.6): those of its second one. -/
def Profile.linked? (own : Profile) (color : List Rat) (digits : Nat := 48) : Option (List Interval) := do
  guard (own.isOf "link")
  let .steps all _ ← own.way? .forward .perceptual | none
  Element.runAll digits all (color.map (Real.ofRat digits))

end Raster.Icc
