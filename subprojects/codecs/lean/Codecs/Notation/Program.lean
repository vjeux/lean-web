import Codecs.Notation.Tree

/-!
# Programs

The functions of a text with what their names are. The texts say it by how a name is written: a variable that begins with a capital letter, and every
syntax element, stay for what comes later, and any other is of its function alone. `codecs-notation` writes it down for each function, and `Codecs.Notation.Link` refuses a
function with a name that is none of these (spec 068 FR21).
-/

namespace Codecs.Notation

/-- A variable: a number when `levels` is 0, or an array with that many levels of indices. -/
structure Variable where
  name : String
  levels : Nat
deriving Repr, Inhabited

structure Parameter extends Variable where
  /-- Whether what the function writes there stays with the caller: the text passes a reference to an array. -/
  isReference : Bool := false
deriving Repr, Inhabited

/-- A function that can run, or a process that its text describes in words. [H.264: 5.9/5 to 9; 5.11/5 to 9; VP9: 4.7/2/1 to 5] -/
structure Routine where
  function : Function
  parameters : List Parameter
  /-- Its own variables, but for the parameters. -/
  locals : List Variable
  /-- Those that a function shares with the process beside which the text defines it: by the names that they have for all. -/
  outer : List (String × String) := []
  /-- What it gives back: nothing, a number (0) or an array. -/
  gives : Option Nat
  /-- The variables that are the outputs of a process. -/
  outputs : List String := []
  /-- What it does before the function and after it: what words say beside pseudo-code, and what a library asks for. -/
  before : List Stmt := []
  after : List Stmt := []
deriving Repr, Inhabited

/-- All that it does. -/
def Routine.body (r : Routine) : List Stmt := r.before ++ r.function.body ++ r.after

structure Program where
  routines : List Routine
  shared : List Variable
  tables : List Table
  constants : List Constant
  /-- The calls that start a process: the name that is called, and the process. -/
  calls : List (String × String) := []
  /-- The variables that have a value from the start, an array in all its places. -/
  given : List (String × Int) := []
  /-- Whether a place of an array can become nothing: by a step, or by an output that is nothing. Where a text does not say what that would mean, a run stops there. -/
  forgets : Bool := false
deriving Inhabited

mutual
/-- A statement without what is said at some places of the text, and without what is kept for that: `.said` has the place of both. -/
def Stmt.without (isOut : String → Bool) : Stmt → Stmt
  | .said place all => if isOut place then .skip else .said place (Stmt.withoutAll isOut all)
  | .block all => .block (Stmt.withoutAll isOut all)
  | .branch c yes no => .branch c (yes.without isOut) (no.without isOut)
  | .whileLoop c body => .whileLoop c (body.without isOut)
  | .doLoop body c => .doLoop (body.without isOut) c
  | .forLoop first c next body => .forLoop (first.without isOut) c (next.without isOut) (body.without isOut)
  | other => other
def Stmt.withoutAll (isOut : String → Bool) : List Stmt → List Stmt
  | [] => []
  | .said place all :: rest => if isOut place then Stmt.withoutAll isOut rest else .said place (Stmt.withoutAll isOut all) :: Stmt.withoutAll isOut rest
  | one :: rest => one.without isOut :: Stmt.withoutAll isOut rest
end

/-- A program that neither asks what some places of the text ask, nor keeps anything for them. -/
def Program.without (p : Program) (isOut : String → Bool) : Program :=
  let of (all : List Stmt) : List Stmt := Stmt.withoutAll isOut all
  { p with routines := p.routines.map fun r => { r with before := of r.before, after := of r.after, function := { r.function with body := of r.function.body } } }

/-- A program that does something before what one of its functions does, and something after it. -/
def Program.also (p : Program) (name : String) (before after : List Stmt := []) : Program :=
  { p with routines := p.routines.map fun r =>
      if r.function.name = name then { r with before := before ++ r.before, after := r.after ++ after } else r }

/-- A program with a shared number more. -/
def Program.with (p : Program) (name : String) (value : Int) : Program :=
  { p with shared := p.shared ++ [{ name, levels := 0 }], given := p.given ++ [(name, value)] }

end Codecs.Notation
