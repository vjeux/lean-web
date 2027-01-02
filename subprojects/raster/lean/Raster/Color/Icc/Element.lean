import Raster.Color.Icc.Pieces

/-!
# The steps of a transform in an ICC profile (ICC.1:2022, 10.10 to 10.13; ICC.1:2001-04, 6.5.7 and 6.5.8)

A tag with tables has up to five steps: curves, a matrix, and a table of several dimensions with values for some colors, between which whoever reads interpolates. `lut8Type` and `lut16Type` have them in one order,
`lutAToBType` and `lutBToAType` in two others, and `multiProcessElementsType` in any order and with numbers that are not between 0 and 1 (`Raster.Color.Icc.Many`).

Values between those of a table are found along one axis after the other, each time on a line (`Element.run`): the texts speak of linear interpolation (10.10, 10.12.3) and leave open how it goes in more than one dimension.
-/

namespace Raster.Icc

open Real (Interval)

/-! ## The steps -/

inductive Element where
  /-- A curve for each channel. -/
  | curves (all : List Curve)
  | pieces (all : List Pieces)
  /-- For each channel that comes out a factor for each that goes in, and a number that is added. In tags with whole numbers what comes out is cut to 0 and 1 (10.12.5). -/
  | matrix (rows : List (List Rat × Rat)) (isCut : Bool)
  /-- Values for all combinations of so many numbers of each channel, which are at even distances from 0 to 1: the last channel's change first, and for each there are as many as channels come out. -/
  | table (grid : List Nat) (outputs : Nat) (values : Numbers)
  /-- Nothing is done to so many channels (10.16.2.5). -/
  | through (channels : Nat)
deriving DecidableEq

namespace Element

/-- How many channels go in and come out. -/
def channels : Element → Nat × Nat
  | .curves all => (all.length, all.length)
  | .pieces all => (all.length, all.length)
  | .matrix rows _ => ((rows.head?.map (·.1.length)).getD 0, rows.length)
  | .table grid outputs _ => (grid.length, outputs)
  | .through channels => (channels, channels)

/-- A table with enough values: at least two on each axis, for there is no line with one. -/
def table? (data : ByteArray) (start width outputs : Nat) (grid : List Nat) : Option Element := do
  -- [ICC.1:2022: 10.16.2.4/20]
  guard (grid ≠ [] && 0 < outputs && grid.all (2 ≤ ·))
  -- [ICC.1:2022: 10.12.3/7; 10.13.5/6; 10.16.2.4/7, 8]
  return .table grid outputs (← Numbers.read? data start width (grid.foldl (· * ·) outputs))

/-- The values of a table for a color, along one axis after the other, before they are divided by the largest number. `first` is how many values stand in front of those that are left to choose from. -/
def interpolated (p : Nat) (values : Numbers) (outputs : Nat) : (axes : List (Nat × Interval)) → (first : Nat) → List Interval
  -- [ICC.1:2022: 10.10/53, 54; 10.11/57, 58; 10.12.3/2, 5, 6; 10.13.5/2, 4, 5; 10.16.2.4/2, 5, 6; ICC.1:2001-04: 6.5.7/44, 45; 6.5.8/46, 47]
  | [], first => (List.range outputs).map fun k => .point (values.scaled (first * outputs + k))
  -- [ICC.1:2022: 10.10/51; 10.11/55; 10.12.3/3; 10.16.2.4/3; ICC.1:2001-04: 6.5.7/42; 6.5.8/44]
  | (count, x) :: axes, first =>
    -- [ICC.1:2022: 10.10/30; 10.11/27; 10.12.1/17; 10.12.3/1; 10.13.1/17; 10.13.5/1; 10.16.2.4/1, 16, 17; ICC.1:2001-04: 6.5.7/14; 6.5.8/14]
    let place := (Curve.clip 0 1 p x).mul (.point (.ofInt (count - 1)))
    let cell (k : Nat) : List Interval :=
      let part := Curve.clip 0 1 p (place.sub (.point (.ofInt k)))
      -- [ICC.1:2022: 10.10/52; 10.11/56; 10.12.3/4; 10.13.5/3; 10.16.2.4/4; ICC.1:2001-04: 6.5.7/43; 6.5.8/45]
      let low := interpolated p values outputs axes (first * count + k)
      if part.high = 0 then low else
        let high := interpolated p values outputs axes (first * count + k + 1)
        -- [ICC.1:2022: 10.10/61; 10.11/67; 10.12.3/20; 10.13.5/18; 10.16.2.4/19]
        List.zipWith (fun a b => (a.add ((b.sub a).mul part)).round (p + 32)) low high
    let k := min (count - 2) (Real.floor place.low).toNat
    let l := min (count - 2) (Real.floor place.high).toNat
    if k = l then cell k else List.zipWith Interval.hull (cell k) (cell l)

/-- What a step makes of a color; none where one of its formulas has no value, and for a color with another number of channels than it has. -/
def run (p : Nat) (own : Element) (color : List Interval) : Option (List Interval) := match own with
  | .curves all => if all.length = color.length then (all.zip color).mapM fun (curve, x) => (curve.at_ p x).map (·.round (p + 32)) else none
  | .pieces all => if all.length = color.length then (all.zip color).mapM fun (curve, x) => curve.at_ p x else none
  -- [ICC.1:2022: 10.16.2.5/2]
  | .through channels => if channels = color.length then some color else none
  | .matrix rows isCut =>
    -- [ICC.1:2022: 10.16.2.3/1]
    if rows.any (·.1.length ≠ color.length) then none else some <| rows.map fun (factors, more) =>
      -- [ICC.1:2022: 10.12.5/5, 6; 10.13.3/5, 6; 10.16.2.3/8, 9]
      let sum := (factors.zip color).foldl (init := Real.ofRat p more) fun sum (factor, x) => if factor = 0 then sum else sum.add ((Real.ofRat p factor).mul x)
      -- [ICC.1:2022: 6.5/3; 9.1/29, 30; 10.10/44; 10.11/47; 10.12.5/8; 10.13.3/8; 10.16.1/6; 10.16.2.1/8; 10.16.2.3/10; ICC.1:2001-04: 6.5.7/31 to 35; 6.5.8/33 to 37]
      (if isCut then Curve.clip 0 1 p sum else sum).round (p + 32)
  | .table grid outputs values =>
    if grid.length ≠ color.length then none else
      let all := interpolated p values outputs (grid.zip color) 0
      -- [ICC.1:2022: 10.16.2.4/18]
      some (if values.width = 4 then all else all.map fun v => (v.div (p + 8) (.point (.ofInt values.most))).round (p + 32))

/-! ## The types that have them -/

/-- So many curves one after the other, each beginning at a multiple of 4 from the beginning of the tag. -/
private def curvesAt? (tag : ByteArray) (i count : Nat) : Option (List Curve) := (several (fun i => (Curve.read? tag i).map fun (curve, j) => (curve, aligned j)) count i).map (·.1)

/-- Three rows of three factors. -/
private def rowsOf (numbers : List Rat) (more : List Rat) (isCut : Bool) : Element :=
  .matrix ((List.range 3).map fun k => ((List.range 3).map fun l => numbers[3 * k + l]?.getD 0, more[k]?.getD 0)) isCut

/-- `lut8Type` and `lut16Type` (10.11, 10.10; version 2, 6.5.8, 6.5.7): a matrix for XYZ alone, curves, a table with as many numbers on each axis, and curves again. -/
def older? (tag : ByteArray) (isXyz : Bool) : Option (List Element) := do
  guard (48 ≤ tag.size)
  -- [ICC.1:2022: 10.10/1, 9, 10; ICC.1:2001-04: 6.5.7/1, 5, 6]
  let isWide := bigEndian tag 0 4 = code "mft2"
  -- [ICC.1:2022: 10.11/1, 8, 9; ICC.1:2001-04: 6.5.8/1, 5, 6]
  guard (isWide || bigEndian tag 0 4 = code "mft1")
  -- [ICC.1:2022: 10.10/11 to 13, 24; 10.11/10 to 12, 20; ICC.1:2001-04: 6.5.7/7, 8; 6.5.8/7, 8]
  let (inputs, outputs, grid) := (bigEndian tag 8 1, bigEndian tag 9 1, bigEndian tag 10 1)
  guard (0 < inputs && 0 < outputs && (!isWide || 52 ≤ tag.size))
  -- [ICC.1:2022: 10.10/14, 25; 10.11/26, 50, 62; ICC.1:2001-04: 6.5.7/9; 6.5.8/13, 40, 53]
  let (before, behind) := if isWide then (bigEndian tag 48 2, bigEndian tag 50 2) else (256, 256)
  -- [ICC.1:2022: 10.10/47, 57; ICC.1:2001-04: 6.5.7/38, 51]
  guard (2 ≤ before && before ≤ 4096 && 2 ≤ behind && behind ≤ 4096)
  -- [ICC.1:2022: 10.10/15; 10.11/13; ICC.1:2001-04: 6.5.8/9]
  let (start, width) := if isWide then (52, 2) else (48, 1)
  let curves (start count entries : Nat) : Option Element := do
    -- [ICC.1:2022: 10.10/50, 59, 60; 10.11/54, 64, 65; ICC.1:2001-04: 6.5.7/41, 53, 54; 6.5.8/43, 55, 56]
    return .curves (← (List.range count).mapM fun k => (Numbers.read? tag (start + width * entries * k) width entries).map Curve.sampled)
  -- [ICC.1:2022: 10.10/16]
  let first ← curves start inputs before
  -- [ICC.1:2022: 10.10/17, 49; 10.11/14, 52, 53; ICC.1:2001-04: 6.5.7/40; 6.5.8/42]
  let middle := start + width * before * inputs
  -- [ICC.1:2022: 10.10/18, 19; 10.11/15]
  let table ← table? tag middle width outputs (List.replicate inputs grid)
  -- [ICC.1:2022: 10.10/20 to 22, 55; 10.11/16 to 18, 60; ICC.1:2001-04: 6.5.7/9, 47 to 49; 6.5.8/9, 49 to 51]
  let last ← curves (middle + width * grid ^ inputs * outputs) outputs behind
  -- It has to be the identity for other colors than XYZ, and counts for nothing there.
  -- [ICC.1:2022: 10.10/14, 38 to 40, 42, 43; 10.11/13, 41 to 43, 45, 46; ICC.1:2001-04: 6.5.7/9, 26 to 28, 30; 6.5.8/9, 28 to 30, 32]
  let matrix := rowsOf ((List.range 9).map fun k => fixed tag (12 + 4 * k)) [] true
  -- [ICC.1:2022: 10.10/2 to 4, 41; 10.11/2 to 4, 44; ICC.1:2001-04: 6.3.1.3/5; 6.3.3/3; 6.3.3.2/9; 6.3.4.1/11; 6.3.4.2/10; 6.3.4.3/10; 6.5.7/2 to 4, 29; 6.5.8/2 to 4, 31]
  return (if isXyz && inputs = 3 then [matrix] else []) ++ [first, table, last]

/-- The table of `lutAToBType` and `lutBToAType` (Tables 46 and 48). -/
private def newerTable? (tag : ByteArray) (i inputs outputs : Nat) : Option Element := do
  guard (i + 20 ≤ tag.size && inputs ≤ 16)
  -- [ICC.1:2022: 10.12.3/14, 15; 10.13.5/13, 14]
  let width := bigEndian tag (i + 16) 1
  -- [ICC.1:2022: 10.12.3/16; 10.13.5/15]
  guard (width = 1 || width = 2)
  -- [ICC.1:2022: 10.12.3/11, 12, 17; 10.13.5/10, 11, 16]
  table? tag (i + 20) width outputs ((List.range inputs).map fun k => bigEndian tag (i + k) 1)

/-- `lutAToBType`, and `lutBToAType` in the other order (10.12, 10.13). A step whose place is 0 is not there, and only four combinations are allowed: the curves "B" always, a matrix together with the curves "M", and a table together
with the curves "A", which there is when other channels come out than go in. [ICC.1:2022: 10.12.1/1; 10.13.1/1] -/
def newer? (tag : ByteArray) (isForward : Bool) : Option (List Element) := do
  -- [ICC.1:2022: 10.12.1/24, 25; 10.13.1/25, 26]
  guard (32 ≤ tag.size && bigEndian tag 0 4 = code (if isForward then "mAB " else "mBA "))
  -- [ICC.1:2022: 10.12.1/26; 10.13.1/27]
  let (inputs, outputs) := (bigEndian tag 8 1, bigEndian tag 9 1)
  -- [ICC.1:2022: 10.12.1/26, 28, 33, 34; 10.13.1/27, 32, 33]
  let place (k : Nat) := bigEndian tag (12 + 4 * k) 4
  -- The connection space is at the end of one and at the beginning of the other, and has the matrix beside it.
  let (near, far) := if isForward then (outputs, inputs) else (inputs, outputs)
  -- [ICC.1:2022: 10.12.1/6 to 12; 10.12.2/2; 10.12.3/19; 10.12.4/6; 10.13.1/5 to 9, 11, 12; 10.13.3/9; 10.13.4/6; 10.13.5/19; 10.13.6/2]
  guard (0 < inputs && 0 < outputs && place 0 ≠ 0 && (place 1 = 0) = (place 2 = 0) && (place 3 = 0) = (place 4 = 0) && (place 3 ≠ 0 || inputs = outputs) && (place 1 = 0 || near = 3 && place 1 + 48 ≤ tag.size))
  -- [ICC.1:2022: 10.12.6/1 to 5; 10.13.2/1 to 5]
  let last := Element.curves (← curvesAt? tag (place 0) near)
  -- [ICC.1:2022: 10.12.5/2 to 4; 10.13.3/2 to 4]
  let numbers := (List.range 12).map fun k => fixed tag (place 1 + 4 * k)
  -- [ICC.1:2022: 10.12.4/1 to 5; 10.12.5/1; 10.13.3/1; 10.13.4/1 to 5]
  let middle ← if place 1 = 0 then some [] else (curvesAt? tag (place 2) near).map fun all => [.curves all, rowsOf (numbers.take 9) (numbers.drop 9) true]
  -- [ICC.1:2022: 10.12.2/1, 3 to 6; 10.13.6/1, 3 to 6]
  let table := (curvesAt? tag (place 4) far).bind fun all => (newerTable? tag (place 3) inputs outputs).map fun own => [Element.curves all, own]
  -- [ICC.1:2022: 10.12.1/35; 10.13.1/34]
  let first ← if place 3 = 0 then some [] else table
  -- [ICC.1:2022: 10.12.1/2 to 4; 10.13.1/2 to 4]
  return if isForward then first ++ middle ++ [last] else last :: middle.reverse ++ first.reverse

/-- All steps, one after the other. [ICC.1:2022: 10.16.2.1/1 to 3] -/
def runAll (p : Nat) (all : List Element) (color : List Interval) : Option (List Interval) := all.foldlM (fun color own => own.run p color) color

end Element

end Raster.Icc
