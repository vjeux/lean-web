import Raster.Color.Icc.Many

/-!
# From one device to another by their ICC profiles (ICC.1:2022, 6, 8.10 and Annexes A, D.6 and F; ICC.1:2001-04, 0.8, 6.3 and Annex A)

A profile goes from the numbers of its device to a connection space and back: to X, Y and Z under the light D50, where white is (0.9642, 1, 0.8249), or to L*, a* and b* of these. Two profiles together go from one device to another
(`convert?`).

Which of its tags does that depends on the rendering intent, and where a profile has several ways the text says which one counts (`Profile.way?`, 8.10.2): the tags with `float32Number`s first, then the tables for that intent, the
tables for the perceptual one, and last the curves with a matrix.
-/

namespace Raster.Icc

open Real (Interval)

/-- The four ways to bring the colors of one device to another that cannot show all of them (6.2, 7.2.15). [ICC.1:2022: 3.1/87; 6.1/3, 4; ICC.1:2001-04: 4.9/1; 6.1.11/1] -/
inductive Intent where
  | perceptual
  | relative
  | saturation
  | absolute
deriving Repr, DecidableEq, Inhabited

/-- By its number in the header (Table 23; version 2, Table 18). -/
def Intent.ofNumber? : Nat → Option Intent
  -- [ICC.1:2022: 7.2.15/7, 8]
  | 0 => some .perceptual
  -- [ICC.1:2022: 7.2.15/9; ICC.1:2001-04: 6.1.11/4]
  | 1 => some .relative
  | 2 => some .saturation
  | 3 => some .absolute
  | _ => none

/-- Its number in the names of the tags with whole numbers: the two colorimetric ones have the same tag (9.1, Table 25). -/
def Intent.table : Intent → String
  | .perceptual => "0"
  -- [ICC.1:2022: 9.1/15; ICC.1:2001-04: 6.3/14]
  | .relative | .absolute => "1"
  | .saturation => "2"

/-- And of those with `float32Number`s (9.2.9 to 9.2.12, 9.2.25 to 9.2.28). -/
def Intent.direct : Intent → String
  | .perceptual => "0"
  | .relative => "1"
  | .saturation => "2"
  -- [ICC.1:2022: 6.2.3/2; 9.1/34]
  | .absolute => "3"

/-! ## The connection space (6.3) -/

/-- X, Y and Z of its white, D50 (6.3.4.3, Table 14; version 2, A.1). [ICC.1:2022: 3.1/67, 69, 75; 6.3.1/1; 6.3.4.3/1, 3; A.2/13; ICC.1:2001-04: A.1/19, 56, 76] -/
def white : Rat × Rat × Rat := (9642 / 10000, 1, 8249 / 10000)

/-- `f` of Annex A.3 and its inverse: a cube root, and for small numbers a line, which goes on below 0 (6.4). -/
def labOf (p : Nat) (x : Interval) : Option Interval :=
  -- [ICC.1:2022: A.3/22]
  let bend := Real.ofRat p (216 / 24389)
  -- [ICC.1:2022: 6.4/6; A.3/21]
  let line (x : Interval) : Interval := ((Real.ofRat p (841 / 108)).mul x).add (Real.ofRat p (4 / 29))
  -- [ICC.1:2022: A.3/15, 17, 19]
  let root (x : Interval) : Option Interval := Coded.power p x (1 / 3)
  -- [ICC.1:2022: A.3/16, 18, 20]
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
  -- [ICC.1:2022: 6.3.2.3/1, 2, 4; A.3/8 to 11]
  let (x, y, z) := (← labOf p (share color.1 white.1), ← labOf p (share color.2.1 white.2.1), ← labOf p (share color.2.2 white.2.2))
  let n (k : Int) : Interval := .point (.ofInt k)
  -- [ICC.1:2022: 3.1/19, 71; 6.4/1; A.3/12, 13]
  return (((n 116).mul y).sub (n 16), (n 500).mul (x.sub y), (n 200).mul (y.sub z))

/-- And back. -/
def toXyz (p : Nat) (color : Light) : Light :=
  let of (q : Rat) := Real.ofRat p q
  let y := (color.1.add (of 16)).mul (of (1 / 116))
  let x := y.add (color.2.1.mul (of (1 / 500)))
  let z := y.sub (color.2.2.mul (of (1 / 200)))
  -- [ICC.1:2022: 6.4/1]
  ((ofLab p x).mul (of white.1), (ofLab p y).mul (of white.2.1), (ofLab p z).mul (of white.2.2))

/-! ## Its numbers in a table (6.3.4.2) -/

/-- How a color of the connection space stands in a tag. [ICC.1:2022: 6.3.4.1/1, 2] -/
inductive Encoding where
  /-- X, Y and Z in `u1Fixed15Number`s, 1 in the middle (Table 11; version 2, Table 80). [ICC.1:2022: 3.1/77] -/
  | xyz
  /-- L* up to 100, and a* and b* from -128 to 127 (Tables 12 and 13), in 8 bits for both versions. [ICC.1:2022: 3.1/73] -/
  | lab
  /-- The same in `lut16Type` and `namedColor2Type`, where 100 and 127 are FF00h (Tables 42 and 43; version 2, Tables 81 and 82). -/
  | older
  /-- `float32Number`s, which are the values themselves. [ICC.1:2022: 6.3.4.1/3; 9.1/32] -/
  | real (isLab : Bool)
deriving DecidableEq

/-- How much 1 is of what stands there, and how much is added, for each of the three. -/
def Encoding.scales : Encoding → List (Rat × Rat)
  -- [ICC.1:2022: 4.8/1, 2; 6.3.4.2/1, 6; 6.3.4.3/4, 5; ICC.1:2001-04: A.1/50, 52]
  | .xyz => List.replicate 3 (65535 / 32768, 0)
  -- [ICC.1:2022: 6.3.4.2/10, 12, 14, 15; 6.3.4.3/6; ICC.1:2001-04: A.1/59, 65; A.2/16]
  | .lab => [(100, 0), (255, -128), (255, -128)]
  -- [ICC.1:2022: 10.10/89, 92 to 96, 98; 10.17/35, 36, 39, 41; ICC.1:2001-04: A.1/57 to 59, 62 to 65; A.2/16]
  | .older => [(65535 * 100 / 65280, 0), (65535 / 256, -128), (65535 / 256, -128)]
  -- [ICC.1:2022: 6.3.4.2/4]
  | .real _ => List.replicate 3 (1, 0)

/-- Whether it is L*, a* and b*. -/
def Encoding.isLab : Encoding → Bool
  | .xyz => false
  | .lab | .older => true
  | .real isLab => isLab

/-- The greatest number that each of the three has: L* ends at 100, which the older numbers have at FF00h already. -/
def Encoding.most : Encoding → List Rat
  -- [ICC.1:2022: 6.4/2; 10.10/90; ICC.1:2001-04: A.1/61]
  | .older => [65280 / 65535, 1, 1]
  | _ => [1, 1, 1]

/-- From the numbers of a tag to X, Y and Z. Above 100 no L* is right (Table 42), and it is cut. -/
def Encoding.decode (own : Encoding) (p : Nat) (color : List Interval) : Option Light := do
  let values := (own.scales.zip color).map fun ((scale, more), x) => ((x.mul (Real.ofRat p scale)).add (Real.ofRat p more)).round (p + 32)
  let [x, y, z] := values | none
  -- [ICC.1:2022: 10.17/37, 38; A.4/12; ICC.1:2001-04: A.2/14]
  return if own.isLab then toXyz p (if own = .older then Curve.clip 0 100 p x else x, y, z) else (x, y, z)

/-- And back. What whole numbers have no place for is cut, each of the three by itself (6.3.4.1, 6.4). -/
def Encoding.encode (own : Encoding) (p : Nat) (color : Light) : Option (List Interval) := do
  -- [ICC.1:2022: 6.4/4; A.4/12; ICC.1:2001-04: A.2/14]
  let (x, y, z) ← if own.isLab then toLab? p color else some color
  let all := (own.scales.zip [x, y, z]).map fun ((scale, more), x) => ((x.sub (Real.ofRat p more)).mul (Real.ofRat p (1 / scale))).round (p + 32)
  -- [ICC.1:2022: 6.3.4.1/4; 6.4/3, 5; 10.10/97; 10.17/40]
  return if own matches .real _ then all else (all.zip own.most).map fun (x, most) => Curve.clip 0 most p x

/-! ## What a profile does (8.10) -/

/-- Where the numbers of a device go: to the connection space, or from it. -/
inductive Direction where
  | forward
  | backward
deriving Repr, DecidableEq

/-- How a profile goes one way. -/
inductive Way where
  /-- By steps, and how the numbers of a connection space stand in front of them and behind them, where there is one: it is behind them on the way from a device, in front of them on the way back, and with an abstract profile on both sides (8.8). -/
  | steps (all : List Element) (first last : Option Encoding)
  /-- By a curve for each channel, and a matrix whose columns are X, Y and Z of each (Annex F.3). -/
  | columns (curves : List Curve) (toXyz : Matrix3)
  /-- By one curve: gray is a part of white (Annex F.2). In a connection space with L* it is that part of 100. -/
  | gray (curve : Curve) (isLab : Bool)
deriving DecidableEq

namespace Profile

/-- The bytes of a tag. -/
def dataOf (own : Profile) (tag : Tag) : ByteArray := own.data.extract tag.offset (tag.offset + tag.size)

/-- The way that the steps of a tag go, by how this tag has the numbers of each of the two connection spaces. A link goes from device to device, and has none (8.6). -/
def along (own : Profile) (direction : Direction) (encodingOf : (isLab : Bool) → Encoding) (all : List Element) : Way :=
  -- [ICC.1:2022: 6.3.4.1/6]
  let side (space : Nat) : Option Encoding := some (encodingOf (space = code "Lab "))
  match direction with
  | .backward => .steps all (side own.header.connection) none
  -- [ICC.1:2022: 8.8/4; 10.10/80, 84; 10.11/34, 38; ICC.1:2001-04: 6.3.4.3/2; 6.5.7/21, 25; 6.5.8/21, 25]
  | .forward => .steps all (if own.isOf "abst" then side own.header.space else none) (if own.isOf "link" then none else side own.header.connection)

/-- The steps of a tag with whole numbers, for this way. A table goes from a device to the connection space in `lutAToBType`, and the other way in `lutBToAType`; the two older types do both. -/
def stepsOf? (own : Profile) (tag : Tag) (direction : Direction) : Option Way := do
  let data := own.dataOf tag
  let type := characters (own.typeOf tag)
  -- [ICC.1:2022: 6.3.4.2/20; 10.10/81, 82, 85; 10.11/35, 36, 39; ICC.1:2001-04: 6.5.7/22, 23; 6.5.8/22, 23, 26]
  let encodingOf (isLab : Bool) : Encoding := if !isLab then .xyz else if type = "mft2" then .older else .lab
  -- The matrix of the older types is for X, Y and Z that go in, which a device can have too.
  let isXyz := (if direction = .forward then own.header.space else own.header.connection) = code "XYZ "
  -- [ICC.1:2022: 9.2.1/5; 9.2.2/6; 9.2.3/5; 9.2.6/5; 9.2.7/5; 9.2.8/6; 10.12.1/36; ICC.1:2001-04: 6.3.1.3/4; 6.3.3.2/4; 6.3.4.1/10; 6.3.4.2/9; 6.3.4.3/9; 6.4.1/3; 6.4.2/3; 6.4.3/2; 6.4.6/3; 6.4.7/3; 6.4.8/3]
  let all ← if type = "mAB " || type = "mBA " then Element.newer? data (direction = .forward) else Element.older? data isXyz
  -- [ICC.1:2022: 10.10/83; 10.11/37; ICC.1:2001-04: 6.5.7/24; 6.5.8/24]
  return own.along direction encodingOf all

def curve? (own : Profile) (name : String) : Option Curve := (own.tag? name).bind fun tag => (Curve.read? (own.dataOf tag) 0).map (·.1)

/-- The curves and the matrix, for three channels (Annex F.3; version 2, 6.3.1.2). -/
def columns? (own : Profile) : Option Way := do
  -- [ICC.1:2022: 8.3.3/12; 8.4.3/13; F.3/16; ICC.1:2001-04: 6.3.1.2/21, 23; 6.3.2.2/20]
  guard (channels? own.header.space = some 3 && own.header.connection = code "XYZ ")
  -- [ICC.1:2022: 9.2.4/3; 9.2.31/3; 9.2.46/3; ICC.1:2001-04: 6.4.4/2; 6.4.20/2; 6.4.40/2]
  let (r, g, b) := (← own.point? "rXYZ", ← own.point? "gXYZ", ← own.point? "bXYZ")
  -- [ICC.1:2022: 9.2.5/3; 9.2.32/3; 9.2.47/3; ICC.1:2001-04: 6.4.5/2; 6.4.21/2; 6.4.41/2]
  return .columns [← own.curve? "rTRC", ← own.curve? "gTRC", ← own.curve? "bTRC"] (Matrix3.flipped ⟨(r, g, b)⟩)

/-- The way that counts for an intent (8.10.2; version 2, 0.8): of the tags with `float32Number`s that of the intent, if all of its steps are known; the tables of the intent; those of the perceptual one; and at last the curves. A link between
two devices and an abstract profile have one tag each (8.10.3). -/
def way? (own : Profile) (direction : Direction) (intent : Intent) : Option Way :=
  -- [ICC.1:2022: 9.1/23; 9.2.1/3; 9.2.2/4; 9.2.3/3; 9.2.6/3; 9.2.7/3; 9.2.8/4; 9.2.9/3; 9.2.10/3; 9.2.11/3; 9.2.12/3; 9.2.25/3; 9.2.26/3; 9.2.27/3; 9.2.28/3; ICC.1:2001-04: 6.3/21, 22; 6.4.1/2; 6.4.2/2; 6.4.6/2; 6.4.7/2; 6.4.8/2]
  let (direct, table) := if direction = .forward then ("D2B", "A2B") else ("B2D", "B2A")
  let isLab := own.header.connection = code "Lab "
  -- [ICC.1:2022: 8.6/10; 8.10.3/1; 9.1/21, 22; ICC.1:2001-04: 6.3/20; 6.3.4.1/8]
  let single := own.isOf "link" || own.isOf "abst"
  -- [ICC.1:2022: 9.1/26]
  let real? (name : String) : Option Way := (own.tag? name).bind fun tag => (processElements (own.dataOf tag)).value?.map (own.along direction .real)
  let whole? (name : String) : Option Way := (own.tag? name).bind fun tag => own.stepsOf? tag direction
  -- [ICC.1:2022: 8.6/18; 8.8/6; 8.10.1/2; 8.10.2/1, 2; 8.10.3/2; 9.2.9/4, 5; 9.2.10/4, 5; 9.2.11/4, 5; 9.2.12/4, 5; 9.2.25/4, 5; 9.2.26/4, 5; 9.2.27/4, 5; 9.2.28/4, 5]
  (real? (direct ++ if single then "0" else intent.direct)).or <|
  -- [ICC.1:2022: 8.2/11; 8.3.2/4; 8.3.3/9; 8.3.4/4; 8.4.2/5; 8.4.3/9; 8.4.4/4; 8.5.3/4; 8.7/10; 8.10.2/3; 9.1/18 to 20; 9.2.2/5; 9.2.3/4; 9.2.7/4; 9.2.8/5; ICC.1:2001-04: 6.3/19; 6.3.1.1/11; 6.3.1.2/26; 6.3.1.3/8; 6.3.2.1/11; 6.3.2.2/23; 6.3.3.1/11; 6.3.3.2/5, 6, 8; 6.3.4.2/14]
  (if single then none else whole? (table ++ intent.table)).or <|
  -- [ICC.1:2022: 9.2.1/4; 9.2.6/4; ICC.1:2001-04: 6.3/16]
  (whole? (table ++ "0")).or <|
  if single then none
  else if own.header.space = code "GRAY" then (own.curve? "kTRC").map (.gray · isLab)
  -- [ICC.1:2022: 8.10.2/5]
  else own.columns?

/-- X, Y and Z under D50 for the numbers of a device, 1 for the largest one. None for an abstract profile and a link, which have no device on one side of a connection space. -/
def connected? (own : Profile) (p : Nat) (intent : Intent) (color : List Interval) : Option Light := do
  match ← own.way? .forward intent with
  | .steps all none (some last) => last.decode p (← Element.runAll p all color)
  | .steps .. => none
  | .columns curves matrix =>
    guard (color.length = 3)
    -- [ICC.1:2022: F.3/2, 4; ICC.1:2001-04: 6.3.1.2/7 to 9; 6.3.2.2/6 to 8]
    let [r, g, b] ← (curves.zip color).mapM fun (curve, x) => curve.at_ p x | none
    -- [ICC.1:2022: 8.3.3/15; 8.4.3/16; F.3/1, 3, 6, 7; ICC.1:2001-04: 6.3.1.2/10, 13; 6.3.2.2/9, 12]
    return Coding.times p matrix (r, g, b)
  | .gray curve isLab =>
    let [x] := color | none
    -- [ICC.1:2022: 9.2.30/4; F.2/1 to 3; ICC.1:2001-04: 6.3.1.1/5, 6; 6.3.2.1/5, 6; 6.3.3.1/5, 6; 6.4.19/2]
    let y ← curve.at_ p x
    -- [ICC.1:2022: F.2/5]
    if isLab then return toXyz p (y.mul (.point (.ofInt 100)), .point 0, .point 0)
    -- [ICC.1:2022: 8.3.4/5; 8.4.4/5; 8.5.3/5; 9.2.30/5, 6; F.2/4, 5; ICC.1:2001-04: 6.3.1.1/7; 6.3.2.1/7; 6.3.3.1/7; 6.4.19/3, 4]
    return (y.mul (Real.ofRat p white.1), y.mul (Real.ofRat p white.2.1), y.mul (Real.ofRat p white.2.2))

/-- And the other way (Annex F.2, F.3): what is no color of the device is cut, each channel by itself. -/
def device? (own : Profile) (p : Nat) (intent : Intent) (color : Light) : Option (List Interval) := do
  match ← own.way? .backward intent with
  | .steps all (some first) none => Element.runAll p all (← first.encode p color)
  | .steps .. => none
  | .columns curves matrix =>
    -- [ICC.1:2022: F.3/10, 11; ICC.1:2001-04: 6.3.1.2/15, 16; 6.3.2.2/14, 15]
    let (r, g, b) := Coding.times p (← matrix.inverse?) color
    -- [ICC.1:2022: F.3/12, 13; ICC.1:2001-04: 6.3.1.2/17 to 20; 6.3.2.2/16 to 19]
    (curves.zip [r, g, b]).mapM fun (curve, x) => curve.inverse? p x
  | .gray curve isLab =>
    let y ← if isLab then (toLab? p color).map fun lab => lab.1.mul (Real.ofRat p (1 / 100)) else some color.2.1
    -- [ICC.1:2022: F.2/6 to 8; ICC.1:2001-04: 6.3.1.1/9; 6.3.2.1/9; 6.3.3.1/9]
    return [← curve.inverse? p y]

/-- The white of a medium under D50 (9.2.36; version 2, 6.4.25), by which the absolute intent differs from the relative one; white itself where a profile has none. [ICC.1:2022: 3.1/58; 9.2.36/4; ICC.1:2001-04: 6.4.25/2; A.3.1.1/1] -/
def mediaWhite (own : Profile) : Rat × Rat × Rat := (own.point? "wtpt").getD white

/-- Whether an intent has a transform of its own in this profile, so that the white of the medium isn't looked at (6.2.3). -/
def isDirect (own : Profile) (direction : Direction) : Bool :=
  match own.way? direction .absolute with
  | some (.steps _ (some (.real _)) _) | some (.steps _ _ (some (.real _))) => (own.tag? (if direction = .forward then "D2B3" else "B2D3")).isSome
  -- [ICC.1:2022: 6.2.3/4; 9.1/36]
  | _ => false

end Profile

/-- X, Y and Z of the darkest color that the perceptual intent of version 4 is made for (6.3.4.3, Table 16). In version 2 it is 0. [ICC.1:2022: 6.3.3.2/3; 6.3.4.3/7, 8, 10] -/
def darkest : Rat × Rat × Rat := (3357 / 1000000, 3479 / 1000000, 2869 / 1000000)

/-- Whether a profile has tables for the perceptual intent, and of which version they are. What a matrix says is no such transform (Table 25). -/
def Profile.perceptual? (own : Profile) (direction : Direction) (intent : Intent) : Option Nat :=
  let (direct, table) := if direction = .forward then ("D2B0", "A2B0") else ("B2D0", "B2A0")
  if intent = .perceptual && ((own.tag? direct).isSome || (own.tag? table).isSome) then some own.header.major else none

/-- The numbers of the connection space from tables of one version as those of the other one have them, white staying white (6.3.4.3). -/
def blackScaled (p : Nat) (from_ to : Option Nat) (color : Light) : Light :=
  -- [ICC.1:2022: 6.3.4.3/13]
  let old (version : Nat) : Bool := version ≤ 2
  let change (x : Interval) (black white : Rat) : Interval := match from_.map old, to.map old with
    -- [ICC.1:2022: 6.3.4.3/14 to 18, 21]
    | some true, some false => (x.mul (Real.ofRat p (1 - black / white))).add (Real.ofRat p black)
    | some false, some true => (x.sub (Real.ofRat p black)).mul (Real.ofRat p (1 / (1 - black / white)))
    | _, _ => x
  -- [ICC.1:2022: 6.3.4.3/19, 20]
  (change color.1 darkest.1 white.1, change color.2.1 darkest.2.1 white.2.1, change color.2.2 darkest.2.2 white.2.2)

/-- From the numbers of one device to those of another, each between 0 and 1. For the absolute intent X, Y and Z are first what the medium of the first one has, and then what they are for that of the second one (6.3.2.2, equations 1 to 6; version 2,
A.3.1.4). -/
def convert? (from_ to : Profile) (intent : Intent) (color : List Rat) (digits : Nat := 48) : Option (List Interval) := do
  let p := digits
  -- [ICC.1:2022: 6.2.1/7, 8; 6.3.4.1/10, 11; A.3/26, 27; E.4/1; ICC.1:2001-04: A.1/48, 49]
  let (x, y, z) ← from_.connected? p intent (color.map (Real.ofRat p))
  if intent ≠ .absolute then return ← to.device? p intent (blackScaled p (from_.perceptual? .forward intent) (to.perceptual? .backward intent) (x, y, z))
  let scaled (x : Interval) (q : Rat) : Interval := (x.mul (Real.ofRat p q)).round (p + 32)
  -- [ICC.1:2022: 6.2.3/6; 6.3.2.1/3; 6.3.2.2/1, 2, 4, 6; ICC.1:2001-04: A.1/25 to 33]
  let whole (m : Rat × Rat × Rat) : Rat × Rat × Rat := (m.1 / white.1, m.2.1 / white.2.1, m.2.2 / white.2.2)
  -- [ICC.1:2022: 6.2.3/5; 9.1/35; ICC.1:2001-04: A.3.1.4/1]
  let a := if from_.isDirect .forward then (1, 1, 1) else whole from_.mediaWhite
  let b := if to.isDirect .backward then (1, 1, 1) else whole to.mediaWhite
  guard (b.1 ≠ 0 && b.2.1 ≠ 0 && b.2.2 ≠ 0)
  -- [ICC.1:2022: 6.2.3/1, 7; 6.3.2.2/7, 8; ICC.1:2001-04: 6.3.3.2/7; A.1/24; A.3.1.3/1; A.3.1.4/2, 3]
  to.device? p intent (scaled x (a.1 / b.1), scaled y (a.2.1 / b.2.1), scaled z (a.2.2 / b.2.2))

/-- What a link makes of the numbers of its first device (8.6): those of its second one. -/
def Profile.linked? (own : Profile) (color : List Rat) (digits : Nat := 48) : Option (List Interval) := do
  guard (own.isOf "link")
  -- [ICC.1:2022: 8.6/8; ICC.1:2001-04: 6.3.4.1/13]
  let .steps all none none ← own.way? .forward .perceptual | none
  Element.runAll digits all (color.map (Real.ofRat digits))

/-- What an abstract profile makes of X, Y and Z under D50 (8.8): another color of the connection space. -/
def Profile.changed? (own : Profile) (p : Nat) (color : Light) : Option Light := do
  let .steps all (some first) (some last) ← own.way? .forward .perceptual | none
  -- [ICC.1:2022: 8.8/4; ICC.1:2001-04: 6.3.4.3/2]
  last.decode p (← Element.runAll p all (← first.encode p color))

end Raster.Icc
