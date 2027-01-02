import Codecs.Notation.Program

/-!
# Everything that a run does not keep to

A program stops at the first condition of its text that does not hold. The one that is made here goes on and notes it, so that one run says all of them. What a text asks for because it could not go on
otherwise is then no help: such a run can end somewhere where nothing has a meaning.
-/

namespace Codecs.Notation

/-- The array that has a 1 for each condition that did not hold: a name that no text has. -/
def broken : String := " broken"

/-- The places of the conditions, each by its number, the last one first. -/
abbrev Collecting := StateM (List String)

mutual
/-- A statement whose conditions stop nothing. They are said by `place`. -/
def Stmt.collecting (place : String) : Stmt → Collecting Stmt
  | .require c => do
    let n ← modifyGet fun all => (all.length, place :: all)
    return .branch c .skip (.assign (.at (.name broken) (.num n)) .is (.num 1))
  | .said place all => return .said place (← Stmt.collectingAll place all)
  | .block all => return .block (← Stmt.collectingAll place all)
  | .branch c yes no => return .branch c (← yes.collecting place) (← no.collecting place)
  | .whileLoop c body => return .whileLoop c (← body.collecting place)
  | .doLoop body c => return .doLoop (← body.collecting place) c
  | .forLoop first c next body => return .forLoop first c next (← body.collecting place)
  | other => return other
def Stmt.collectingAll (place : String) : List Stmt → Collecting (List Stmt)
  | [] => return []
  | one :: rest => return (← one.collecting place) :: (← Stmt.collectingAll place rest)
end

/-- The program that goes on behind every condition that does not hold, and the places of its conditions by their numbers. -/
def Program.collecting (p : Program) : Program × Array String :=
  let (routines, places) := (p.routines.mapM (m := Collecting) fun r => do
    let body ← Stmt.collectingAll r.function.name r.body
    return { r with before := [], after := [], function := { r.function with body } }).run []
  ({ p with routines, shared := p.shared ++ [{ name := broken, levels := 1 }] }, places.reverse.toArray)

end Codecs.Notation
