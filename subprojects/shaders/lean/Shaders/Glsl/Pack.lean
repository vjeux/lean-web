import Shaders.Glsl.Type

/-!
# Counting variables

Appendix A, §7, of GLSL ES 1.00 and §11 of GLSL ES 3.00: whether some variables fit into a grid of registers with four columns. WebGL 1.0 (§6.26) has a program fail exactly when this algorithm does.
-/

namespace Shaders.Glsl

/-- A variable for the algorithm: how many rows and columns it takes, and whether it is flat. -/
structure Packed where
  rows : Nat
  columns : Nat
  /-- The place of its type in the order of the algorithm. -/
  order : Nat
  isFlat : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- What a variable of a type without structures takes. A matrix is a square one of its greater side, and one of two columns and rows takes two whole rows. -/
def packedOf (t : GlslType) (count : Nat) (isFlat : Bool) : Packed := match t with
  | .mat c r => match max c r with
    | 4 => { rows := 4 * count, columns := 4, order := 0, isFlat }
    | 2 => { rows := 2 * count, columns := 4, order := 1, isFlat }
    | n => { rows := n * count, columns := n, order := 3, isFlat }
  | .vec 4 _ => { rows := count, columns := 4, order := 2, isFlat }
  | .vec 3 _ => { rows := count, columns := 3, order := 4, isFlat }
  | .vec 2 _ => { rows := count, columns := 2, order := 5, isFlat }
  | _ => { rows := count, columns := 1, order := 6, isFlat }

/-- The variables that a type has for the algorithm, where each member of a structure is one. -/
def flattenedFor (structs : Structs) (isFlat : Bool) : (fuel : Nat) → (count : Nat) → GlslType → List Packed
  | 0, _, _ => []
  | fuel + 1, count, t => match t with
    | .array of n => flattenedFor structs isFlat fuel (count * n) of
    | .struct id => ((structs[id]?.map (·.fields)).getD []).flatMap fun f => flattenedFor structs isFlat fuel count f.type
    | .void => []
    | t => [packedOf t count isFlat]

/-- A row: which columns are taken, and whether what is there is flat. -/
structure Row where
  taken : List Bool := [false, false, false, false]
  isFlat : Option Bool := none
deriving Repr, Inhabited

abbrev Grid := Array Row

/-- Whether a variable can be at a place. -/
def Grid.isFree (g : Grid) (p : Packed) (row column : Nat) : Bool := (List.range p.rows).all fun i => match g[row + i]? with
  | none => false
  | some r => ((r.taken.drop column).take p.columns).all (!·) && r.isFlat.all (· = p.isFlat)

def Grid.place (g : Grid) (p : Packed) (row column : Nat) : Grid := (List.range p.rows).foldl (init := g) fun g i => g.modify (row + i) fun r =>
  { taken := r.taken.zipIdx.map fun (t, c) => t || (column ≤ c && c < column + p.columns), isFlat := some p.isFlat }

/-- The first row in some order where a variable fits. -/
def Grid.find? (g : Grid) (p : Packed) (column : Nat) (isFromEnd : Bool := false) : Option Nat :=
  let last := g.size + 1 - p.rows
  let rows := if p.rows ≤ g.size then List.range last else []
  (if isFromEnd then rows.reverse else rows).find? fun row => g.isFree p row column

/-- How many rows of a column are free. -/
def Grid.space (g : Grid) (column : Nat) : Nat := g.foldl (fun n r => if r.taken.getD column true then n else n + 1) 0

/-- Put one variable into the grid. Two columns are tried at the left from above and then at the right from below, and one column where it leaves the least space. -/
def Grid.add (g : Grid) (p : Packed) : Option Grid :=
  if p.columns ≥ 3 then (g.find? p 0).map fun row => g.place p row 0
  else if p.columns = 2 then match g.find? p 0 with
    | some row => some (g.place p row 0)
    | none => (g.find? p 2 true).map fun row => g.place p row 2
  else
    let fitting := (List.range 4).filterMap fun c => (g.find? p c).map fun row => (g.space c, c, row)
    (fitting.foldl (init := (none : Option (Nat × Nat × Nat))) fun best (space, c, row) => match best with
      | some (least, _, _) => if space < least then some (space, c, row) else best
      | none => some (space, c, row)).map fun (_, c, row) => g.place p row c

/-- Whether all variables fit into so many rows, each in its turn: by their types, the largest array of each first, and the flat ones in front of the others. -/
def fits (rows : Nat) (all : List Packed) : Bool :=
  let before (a b : Packed) : Bool := a.order < b.order || (a.order = b.order && (b.rows < a.rows || (a.rows = b.rows && (a.isFlat || !b.isFlat))))
  let start : Grid := Array.replicate rows {}
  ((all.mergeSort before).foldlM (init := start) fun (g : Grid) p => g.add p).isSome

end Shaders.Glsl
