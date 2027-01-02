import Raster.Color.Icc.Curve

/-!
# The steps of a transform in an ICC profile (ICC.1:2022, 10.10 to 10.13 and 10.16; ICC.1:2001-04, 6.5.7 and 6.5.8)

A tag with tables has up to five steps: curves, a matrix, and a table of several dimensions with values for some colors, between which whoever reads interpolates. `lut8Type` and `lut16Type` have them in one order,
`lutAToBType` and `lutBToAType` in two others, and `multiProcessElementsType` in any order and with numbers that are not between 0 and 1.

Values between those of a table are found along one axis after the other, each time on a line (`Element.run`): the texts speak of linear interpolation (10.10, 10.12.3) and leave open how it goes in more than one dimension.
-/

namespace Raster.Icc

open Real (Interval)

/-! ## Curves of several pieces (10.16.2.2) -/

/-- A piece of a curve: one of the three formulas of Table 60, or values at even distances up to its end. -/
inductive Piece where
  /-- `(a * x + b) ^ g + c` -/
  | power (g a b c : Rat)
  /-- `a * log10 (b * x ^ g + c) + d` -/
  | logarithm (g a b c d : Rat)
  /-- `a * b ^ (c * x + d) + e` -/
  | exponential (a b c d e : Rat)
  | sampled (values : Numbers)
deriving DecidableEq

/-- The pieces, and the numbers where one ends and the next one begins: one less than pieces. -/
structure Pieces where
  breaks : List Rat
  pieces : List Piece
deriving DecidableEq

namespace Pieces

private def reals? (data : ByteArray) (i count : Nat) : Option (List Rat) := (List.range count).mapM fun k => if i + 4 * k + 4 ≤ data.size then real? data (i + 4 * k) else none

/-- A piece at some place, and where it ends (Tables 59 to 61). -/
def piece? (data : ByteArray) (i : Nat) : Option (Piece × Nat) := do
  guard (i + 12 ≤ data.size)
  if bigEndian data i 4 = code "parf" then
    match bigEndian data (i + 8) 2 with
    -- [ICC.1:2022: 10.16.2.2/35, 38]
    | 0 => let [g, a, b, c] ← reals? data (i + 12) 4 | none
           return (.power g a b c, i + 28)
    | 1 => let [g, a, b, c, d] ← reals? data (i + 12) 5 | none
           return (.logarithm g a b c d, i + 32)
    | 2 => let [a, b, c, d, e] ← reals? data (i + 12) 5 | none
           return (.exponential a b c d e, i + 32)
    | _ => none
  else
    guard (bigEndian data i 4 = code "samf")
    let count := bigEndian data (i + 8) 4
    -- [ICC.1:2022: 10.16.2.2/45]
    guard (0 < count)
    return (.sampled (← Numbers.read? data (i + 12) 4 count), i + 12 + 4 * count)

/-- A curve at some place (Table 58). The first and the last piece go without an end, so they are formulas. -/
def read? (data : ByteArray) (i : Nat) : Option Pieces := do
  guard (i + 12 ≤ data.size && bigEndian data i 4 = code "curf")
  let count := bigEndian data (i + 8) 2
  guard (0 < count)
  -- [ICC.1:2022: 10.16.2.2/23 to 26]
  let breaks ← reals? data (i + 12) (count - 1)
  -- [ICC.1:2022: 10.16.2.2/1, 20]
  let (pieces, _) ← several (piece? data) count (i + 12 + 4 * (count - 1))
  let isSampled (piece : Option Piece) : Bool := piece matches some (.sampled _)
  -- [ICC.1:2022: 10.16.2.2/11, 22, 23]
  guard (!isSampled pieces.head? && !isSampled pieces.getLast? && (breaks.zip breaks.tail).all fun (a, b) => a ≤ b)
  return { breaks, pieces }

/-- The value of a formula. -/
def formulaAt (p : Nat) (x : Interval) : Piece → Option Interval
  -- [ICC.1:2022: 10.16.2.2/38, 39]
  | .power g a b c => (Curve.raised p (((Real.ofRat p a).mul x).add (Real.ofRat p b)) g).map (·.add (Real.ofRat p c))
  | .logarithm g a b c d => do
    let inside := ((Real.ofRat p b).mul (← Curve.raised p x g)).add (Real.ofRat p c)
    guard (0 < inside.low)
    return ((Real.ofRat p a).mul ((← inside.ln p).div p (← (Interval.point 10).ln p))).add (Real.ofRat p d)
  | .exponential a b c d e => do
    guard (0 < b)
    return ((Real.ofRat p a).mul (← (((Real.ofRat p c).mul x).add (Real.ofRat p d)).mul (← (Real.ofRat p b).ln p) |>.exp p)).add (Real.ofRat p e)
  | .sampled _ => none

/-- The value for a number: that of the first piece that has it. Values of a table begin with what the piece before gives at its end. -/
def at_ (own : Pieces) (p : Nat) (x : Interval) : Option Interval :=
  let rec go (low : Option Rat) (before : Option Interval) : (pieces : List Piece) → (breaks : List Rat) → Option Interval
    | [], _ => none
    | piece :: pieces, breaks =>
      let high := breaks.head?
      -- What the piece gives for a part of its numbers.
      let value (x : Interval) : Option Interval := match piece, low, high with
        | .sampled values, some low, some high => do
          -- [ICC.1:2022: 10.16.2.2/49]
          let first ← before
          if high ≤ low then return first
          let at_ (x : Dyadic) : Interval :=
            -- [ICC.1:2022: 10.16.2.2/46, 47]
            let place := (((Interval.point x).sub (Real.ofRat p low)).mul (Real.ofRat p (values.count / (high - low)))).round (p + 32)
            let k := min (values.count - 1) (Real.floor place.low).toNat
            -- [ICC.1:2022: 10.16.2.2/48]
            let begin_ : Interval := if k = 0 then first else .point (values.scaled (k - 1))
            let part := Curve.clip 0 1 p (place.sub (.point (.ofInt k)))
            -- [ICC.1:2022: 10.16.2.2/50]
            begin_.add (((Interval.point (values.scaled k)).sub begin_).mul part)
          let inside := (List.range values.count).filterMap fun k => let here := Real.ofRat p (low + ((k + 1 : Nat) : Rat) * (high - low) / values.count)
            if x.low ≤ here.high ∧ here.low ≤ x.high then some (values.scaled k) else none
          return (inside.foldl (fun i v => i.hull (.point v)) ((at_ x.low).hull (at_ x.high))).round (p + 32)
        | piece, _, _ => (formulaAt p x piece).map (·.round (p + 32))
      match high with
      -- [ICC.1:2022: 10.16.2.2/31]
      | none => value x
      | some high =>
        -- [ICC.1:2022: 10.16.2.2/28]
        let end_ := Real.ofRat p high
        -- [ICC.1:2022: 10.16.2.2/10, 29]
        if x.high ≤ end_.low then value x
        else
          let rest := go (some high) (value end_) pieces breaks.tail
          -- [ICC.1:2022: 10.16.2.2/30]
          if end_.high < x.low then rest
          else do return (← value ⟨x.low, end_.high⟩).hull (← rest)
  -- [ICC.1:2022: 10.16.2.2/21]
  go none none own.pieces own.breaks

end Pieces

/-! ## The steps -/

inductive Element where
  /-- A curve for each channel. -/
  | curves (all : List Curve)
  | pieces (all : List Pieces)
  /-- For each channel that comes out a factor for each that goes in, and a number that is added. In tags with whole numbers what comes out is cut to 0 and 1 (10.12.5). -/
  | matrix (rows : List (List Rat × Rat)) (isCut : Bool)
  /-- Values for all combinations of so many numbers of each channel, which are at even distances from 0 to 1: the last channel's change first, and for each there are as many as channels come out. -/
  | table (grid : List Nat) (outputs : Nat) (values : Numbers)
deriving DecidableEq

namespace Element

/-- How many channels go in and come out. -/
def channels : Element → Nat × Nat
  | .curves all => (all.length, all.length)
  | .pieces all => (all.length, all.length)
  | .matrix rows _ => ((rows.head?.map (·.1.length)).getD 0, rows.length)
  | .table grid outputs _ => (grid.length, outputs)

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

/-- What a step makes of a color; none where one of its formulas has no value. -/
def run (p : Nat) (own : Element) (color : List Interval) : Option (List Interval) := match own with
  | .curves all => if all.length = color.length then (all.zip color).mapM fun (curve, x) => (curve.at_ p x).map (·.round (p + 32)) else none
  | .pieces all => if all.length = color.length then (all.zip color).mapM fun (curve, x) => curve.at_ p x else none
  | .matrix rows isCut =>
    some <| rows.map fun (factors, more) =>
      -- [ICC.1:2022: 10.12.5/5, 6; 10.13.3/5, 6; 10.16.2.3/8, 9]
      let sum := (factors.zip color).foldl (init := Real.ofRat p more) fun sum (factor, x) => if factor = 0 then sum else sum.add ((Real.ofRat p factor).mul x)
      -- [ICC.1:2022: 10.10/44; 10.11/47; 10.12.5/8; 10.13.3/8; 10.16.2.1/8; 10.16.2.3/10; ICC.1:2001-04: 6.5.7/31 to 35; 6.5.8/33 to 37]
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

/-- `multiProcessElementsType` (10.16): steps in any order. None where one is of a kind that is not known, and then the tag is not used, or where the channels of one are not those of the next. [ICC.1:2022: 9.1/29] -/
def many? (tag : ByteArray) : Option (List Element) := do
  -- [ICC.1:2022: 9.2.9/6; 9.2.10/6; 9.2.11/6; 9.2.12/6; 9.2.25/6; 9.2.26/6; 9.2.27/6; 9.2.28/6; 10.16.1/13, 14]
  guard (16 ≤ tag.size && bigEndian tag 0 4 = code "mpet")
  -- [ICC.1:2022: 10.16.1/15]
  let (inputs, outputs, count) := (bigEndian tag 8 2, bigEndian tag 10 2, bigEndian tag 12 4)
  -- [ICC.1:2022: 10.16.1/16]
  guard (0 < count && 16 + 8 * count ≤ tag.size)
  let element (k : Nat) : Option (Option Element) := do
    -- [ICC.1:2022: 4.4/4; 10.16.1/17]
    let (start, size) := (bigEndian tag (16 + 8 * k) 4, bigEndian tag (20 + 8 * k) 4)
    guard (12 ≤ size && start + size ≤ tag.size)
    -- [ICC.1:2022: 10.16.1/18]
    let own := tag.extract start (start + size)
    let (ins, outs) := (bigEndian own 8 2, bigEndian own 10 2)
    -- [ICC.1:2022: 10.16.1/2]
    match characters (bigEndian own 0 4) with
    -- [ICC.1:2022: 10.16.1/3]
    | "cvst" =>
      -- [ICC.1:2022: 10.16.2.2/8, 9]
      guard (ins = outs && 12 + 8 * ins ≤ own.size)
      -- [ICC.1:2022: 10.16.2.2/12, 13]
      return some (.pieces (← (List.range ins).mapM fun c => Pieces.read? own (bigEndian own (12 + 8 * c) 4)))
    -- [ICC.1:2022: 10.16.1/3]
    | "matf" =>
      guard (12 + 4 * outs * (ins + 1) ≤ own.size)
      -- [ICC.1:2022: 9.1/26; 10.16.1/6; 10.16.2.3/2]
      let number (k : Nat) : Option Rat := real? own (12 + 4 * k)
      -- [ICC.1:2022: 6.5/3; 9.1/30; 10.16.2.3/1, 3, 4]
      return some (.matrix (← (List.range outs).mapM fun row => do return (← (List.range ins).mapM fun c => number (ins * row + c), ← number (ins * outs + row))) false)
    -- [ICC.1:2022: 10.16.1/3]
    | "clut" =>
      guard (28 ≤ own.size && ins ≤ 16)
      -- [ICC.1:2022: 10.16.2.4/11, 12, 14]
      return some (← table? own 28 4 outs ((List.range ins).map fun c => bigEndian own (12 + c) 1))
    -- For later, and until then they change nothing (10.16.2.5).
    -- [ICC.1:2022: 10.16.2.5/1 to 3, 6]
    | "bACS" | "eACS" => guard (ins = outs); return none
    -- [ICC.1:2022: 10.16.1/7]
    | _ => none
  -- [ICC.1:2022: 10.16.1/1, 5]
  let all := (← (List.range count).mapM element).filterMap id
  -- [ICC.1:2022: 10.16.2.1/4 to 7]
  guard ((all.head?.map (·.channels.1)).getD inputs = inputs && (all.getLast?.map (·.channels.2)).getD outputs = outputs && (all.zip all.tail).all fun (a, b) => a.channels.2 = b.channels.1)
  return all

/-- All steps, one after the other. [ICC.1:2022: 10.16.2.1/1 to 3] -/
def runAll (p : Nat) (all : List Element) (color : List Interval) : Option (List Interval) := all.foldlM (fun color own => own.run p color) color

end Element

end Raster.Icc
