import Raster.Color.Icc.Element

/-!
# `multiProcessElementsType` (ICC.1:2022, 10.16)

A tag of this type has elements that a color goes through one after the other: sets of curves, matrices and tables, in any order and any number. Their numbers are `float32Number`s, which can be below 0 and above 1, and nothing that comes out of an
element is cut.

Each table of the text that says what stands where is a reader here (`Reading`), in the order of the text: a curve with its segments, the kinds of elements, and the tag.
-/

namespace Raster.Icc

/-! ## Curves (10.16.2.2) -/

/-- A segment, and where it ends: a formula (Tables 59 and 60), or samples (Table 61). -/
def segment (own : ByteArray) (i : Nat) : Reading (Piece × Nat) := do
  guard (i + 12 ≤ own.size)
  -- [ICC.1:2022: 10.16.2.2/33, 44]
  keep (isZero own (i + 4) 4)
  match characters (bigEndian own i 4) with
  | "parf" =>
    -- [ICC.1:2022: 10.16.2.2/33]
    keep (isZero own (i + 10) 2)
    -- [ICC.1:2022: 10.16.2.2/35, 38]
    match bigEndian own (i + 8) 2 with
    | 0 => let some [g, a, b, c] := reals? own (i + 12) 4 | failure
           return (.power g a b c, i + 28)
    | 1 => let some [g, a, b, c, d] := reals? own (i + 12) 5 | failure
           return (.logarithm g a b c d, i + 32)
    | 2 => let some [a, b, c, d, e] := reals? own (i + 12) 5 | failure
           return (.exponential a b c d e, i + 32)
    | _ => failure
  | "samf" =>
    -- [ICC.1:2022: 10.16.2.2/44]
    let count := bigEndian own (i + 8) 4
    -- [ICC.1:2022: 10.16.2.2/45]
    guard (1 ≤ count)
    let some values := Numbers.read? own (i + 12) 4 count | failure
    return (.sampled values, i + 12 + 4 * count)
  | _ => failure

/-- So many segments, one behind the other, and where the last one ends. -/
def segments (own : ByteArray) : (count i : Nat) → Reading (List Piece × Nat)
  | 0, i => return ([], i)
  | count + 1, i => do
    let (first, next) ← segment own i
    let (rest, stop) ← segments own count next
    return (first :: rest, stop)

/-- A curve (Table 58), and where it ends. -/
def curveAt (own : ByteArray) (i : Nat) : Reading (Pieces × Nat) := do
  -- [ICC.1:2022: 10.16.2.2/26]
  guard (i + 12 ≤ own.size && bigEndian own i 4 = code "curf")
  -- [ICC.1:2022: 10.16.2.2/27]
  keep (isZero own (i + 4) 4 && isZero own (i + 10) 2)
  let count := bigEndian own (i + 8) 2
  -- [ICC.1:2022: 10.16.2.2/20]
  guard (1 ≤ count)
  -- [ICC.1:2022: 10.16.2.2/23 to 25, 27]
  let some breaks := reals? own (i + 12) (count - 1) | failure
  -- [ICC.1:2022: 10.16.2.2/11]
  guard ((breaks.zip breaks.tail).all fun (a, b) => a ≤ b)
  -- [ICC.1:2022: 10.16.2.2/27]
  let (pieces, stop) ← segments own count (i + 8 + 4 * count)
  let isSampled (piece : Option Piece) : Bool := piece matches some (.sampled _)
  -- [ICC.1:2022: 10.16.2.2/22, 23]
  guard (!isSampled pieces.head? && !isSampled pieces.getLast?)
  return ({ breaks, pieces }, stop)

/-! ## The kinds of elements -/

/-- Whether things begin where they have to by the list of their places: the first one right behind that list, and each at a multiple of 4. They can share their bytes, so the list is in no order. -/
def areBehind (start : Nat) (places : List (Nat × Nat)) : Bool := places.any (·.1 = start) && places.all fun (i, _) => start ≤ i && i % 4 = 0

/-- A set of curves, one for each channel (Table 57). -/
def curveSet (own : ByteArray) (p q : Nat) : Reading Element := do
  -- [ICC.1:2022: 10.16.2.2/8, 9]
  guard (p = q && 0 < p && 12 + 8 * p ≤ own.size)
  -- [ICC.1:2022: 10.16.2.2/5, 12]
  let places := (List.range p).map fun k => position own (12 + 8 * k)
  -- [ICC.1:2022: 10.16.2.2/14, 16]
  keep (areBehind (12 + 8 * p) places)
  -- [ICC.1:2022: 10.16.2.2/1, 13]
  return .pieces (← places.mapM fun (i, size) => do
    let (curve, stop) ← curveAt own i
    -- [ICC.1:2022: 10.16.2.2/5]
    keep (stop = i + size)
    return curve)

/-- A matrix with a number that is added for each channel that comes out (Table 62). -/
def matrixElement (own : ByteArray) (p q : Nat) : Reading Element := do
  guard (0 < p && 0 < q)
  -- [ICC.1:2022: 10.16.2.3/7]
  keep (own.size = 12 + 4 * q * (p + 1))
  -- [ICC.1:2022: 10.16.2.3/1, 2]
  let some all := reals? own 12 (q * (p + 1)) | failure
  -- First the rows, one behind the other, and behind them all that is added.
  -- [ICC.1:2022: 10.16.2.3/3, 4]
  return .matrix ((List.range q).map fun i => ((all.drop (p * i)).take p, all[p * q + i]?.getD 0)) false

/-- A table of colors (Table 63). -/
def colorTable (own : ByteArray) (p q : Nat) : Reading Element := do
  guard (28 ≤ own.size && p ≤ 16)
  -- [ICC.1:2022: 10.16.2.4/11, 12]
  let grid := (List.range p).map fun k => bigEndian own (12 + k) 1
  -- [ICC.1:2022: 10.16.2.4/13]
  keep (isZero own (12 + p) (16 - p))
  -- [ICC.1:2022: 10.16.2.4/7, 8, 14]
  keep (own.size = 28 + grid.foldl (· * ·) (4 * q))
  -- [ICC.1:2022: 10.16.2.4/1 to 3]
  let some table := Element.table? own 28 4 q grid | failure
  return table

/-- An element by its signature (Table 56). None for one of a kind that the text does not have. -/
def element (own : ByteArray) : Reading Element := do
  guard (12 ≤ own.size)
  -- [ICC.1:2022: 10.16.2.1/12; 10.16.2.2/5; 10.16.2.3/7; 10.16.2.4/10; 10.16.2.5/4, 5]
  keep (isZero own 4 4)
  -- [ICC.1:2022: 10.16.2.1/12]
  let (p, q) := (bigEndian own 8 2, bigEndian own 10 2)
  -- [ICC.1:2022: 10.16.1/2, 3]
  match characters (bigEndian own 0 4) with
  | "cvst" => curveSet own p q
  | "matf" => matrixElement own p q
  | "clut" => colorTable own p q
  -- For later, and until then they change nothing (Tables 64 and 65).
  -- [ICC.1:2022: 10.16.2.5/1 to 6]
  | "bACS" | "eACS" => guard (p = q); keep (own.size = 16); return .through p
  -- [ICC.1:2022: 10.16.1/7]
  | _ => failure

/-! ## The tag -/

/-- Whether an element takes as many channels as the one in front of it gives, the first one as many as go into the tag, and the last one gives as many as come out of it. [ICC.1:2022: 10.16.2.1/4 to 7] -/
def doAgree (inputs outputs : Nat) (all : List Element) : Bool :=
  (all.foldl (init := some inputs) fun channels own => if channels = some own.channels.1 then some own.channels.2 else none) = some outputs

/-- The elements of a tag in their order (Table 55). -/
def processElements (tag : ByteArray) : Reading (List Element) := do
  -- [ICC.1:2022: 9.2.9/6; 9.2.10/6; 9.2.11/6; 9.2.12/6; 9.2.25/6; 9.2.26/6; 9.2.27/6; 9.2.28/6; 10.16.1/13, 14]
  guard (16 ≤ tag.size && bigEndian tag 0 4 = code "mpet")
  -- [ICC.1:2022: 10.16.1/15]
  let (inputs, outputs, count) := (bigEndian tag 8 2, bigEndian tag 10 2, bigEndian tag 12 4)
  -- [ICC.1:2022: 10.16.1/16]
  guard (1 ≤ count && 16 + 8 * count ≤ tag.size)
  -- [ICC.1:2022: 10.16.1/17]
  let places := (List.range count).map fun k => position tag (16 + 8 * k)
  -- [ICC.1:2022: 10.16.1/19, 21]
  keep (areBehind (16 + 8 * count) places)
  -- [ICC.1:2022: 10.16.1/1, 5, 18; 10.16.2.1/1]
  let all ← places.mapM fun (start, size) => do
    guard (start + size ≤ tag.size)
    element (tag.extract start (start + size))
  guard (doAgree inputs outputs all)
  return all

end Raster.Icc
