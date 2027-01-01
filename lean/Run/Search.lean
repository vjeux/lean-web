import Std.Data.HashSet
import Ecma.Refs

/-!
# The search for what a run can still reach

What the runners have in common that let go of the rest (`Run.Turns`, `Run.LettingGo`): how a search goes through the values that have others in them, and the count of what had to be computed again.
-/

namespace Run

open Ecma

/-- How often a state had to be computed again, in this process. -/
initialize recomputations : IO.Ref Nat ← IO.mkRef 0

private unsafe def countedUnsafe {α : Type} (f : Unit → α) : Unit → α := fun u =>
  unsafeBaseIO do
    recomputations.modify (· + 1)
    return f u

/-- `f`. When compiled code calls it, `recomputations` counts that. -/
@[implemented_by countedUnsafe]
def counted {α : Type} (f : Unit → α) : Unit → α := f

/-- Where in memory the lists inside of values are that a search has been to. -/
abbrev Been := Std.HashSet Nat

/-- The addresses in `values` and in the lists `more`, in front of `acc`, but for what is in a closure that the search has been to. A closure is where
its list of captured values is, and that stays where it is as long as the search takes, since it's a part of a value. -/
private unsafe def addOnce {S : Sorts} (been : Been) (acc : List Ref) : (values : List (Val S)) → (more : List (List (Val S))) → Been × List Ref
  | [], [] => (been, acc)
  | [], values :: more => addOnce been acc values more
  | v :: values, more => match v with
    | .sym r | .obj r | .list r | .record r | .node r _ => addOnce been (r :: acc) values more
    | .prop o k => addOnce been (o :: acc) (k :: values) more
    | .completion _ v w => addOnce been acc (v :: w :: values) more
    | .closure _ vs | .rest vs =>
      -- an object is at a multiple of 8
      match been.containsThenInsert (ptrAddrUnsafe vs >>> 3).toNat with
      | (true, been) => addOnce been acc values more
      | (false, been) => addOnce been acc vs (values :: more)
    | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .math _ | .enum _ | .alg _ | .text _ | .real _ | .charSet _ | .interval .. |
      .absent => addOnce been acc values more

private unsafe def lookUnsafe {S : Sorts} (been : Been) (v : Val S) (acc : List Ref) : Been × List Ref := addOnce been acc [v] []

/-- Puts the addresses in a value in front of `acc`. When compiled code calls it, it leaves out what it has been to, and remembers where it has been
now. A closure can have others in it: the matcher of a regular expression has what is matched after it, and thousands of activations have most of
that in common. The search goes through it once instead of once for each. What it leaves out was found before, and a search that missed
something would change no state (`Live.state_drop`). -/
@[implemented_by lookUnsafe]
def look {S : Sorts} (been : Been) (v : Val S) (acc : List Ref) : Been × List Ref := (been, v.addRefs acc)

end Run
