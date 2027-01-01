import Ecma.Machine.Walk
import NodeHost.World

/-!
# Calls of V8

What V8 does for C++ is an algorithm in the notation, beside those of ECMA-262. C++ calls it here: the algorithm runs on the store of the machine until it returns, and C++ goes on with its value.

Some algorithms come to where they can't go on by themselves: to a function of JavaScript, back to C++, or to something that the run takes from outside. Then nothing of that run counts. The call
becomes a question, and the machine makes it from its beginning, in its own steps. Both ways give the same, for a run depends on nothing but what it begins with. So nobody has to say of a function
of V8 whether it can run JavaScript.
-/

namespace NodeHost

open Ecma Ecma.Machine
open Node.Cpp (M Ptr Stop State Answer missing undefined)

/-- What an algorithm of V8 can do by itself on the memory of C++: read and write it. Everything else is the host's, and ends the attempt. -/
abbrev Small := (alg : AlgId) → (args : List Val) → State → Option (Val × State)

/-- The host while an algorithm runs at once. The store of the machine is the machine's then, and the host's state has an empty one in its place. -/
def atOnce (small : Small) : HostOps Js where
  State := State
  Choice := Empty
  op alg args _ σ s :=
    let whole : State := { s with world := { s.world with inner := { s.world.inner with store := σ } } }
    match small alg args whole with
    | some (v, s) => .value v s.world.inner.store { s with world := { s.world with inner := { s.world.inner with store := Js.empty } } }
    | none => .stop (.unsupported alg)

/-- How many steps an algorithm may take at once. One that takes more is asked, so that it isn't done again each time that C++ begins anew. -/
def most : Nat := 200000

/-- Who runs the algorithms. -/
class Runner where
  program : Machine.Program
  small : Small
  /-- The algorithms that are always asked, for they run JavaScript or take long. -/
  isAsked : AlgId → Bool

/-- Runs an algorithm at once; nothing when it comes to where it can't go on. -/
def tryAtOnce [R : Runner] (c : Call) (s : State) : Option (Val × State) :=
  let w := s.world.inner
  let rest : State := { s with world := { s.world with inner := { w with store := Js.empty } } }
  match activate R.program c.alg c.args w.store with
  | .error _ => none
  | .ok (frame, σ) => match runWalking most R.program (atOnce R.small) ⟨[frame], w.contexts, w.agent, σ, rest, 0⟩ [] with
    | .done v c _ => some (v, { c.host with world := { c.host.world with inner := { c.host.world.inner with store := c.store, contexts := c.context } } })
    | _ => none

/-- C++ calls an algorithm of V8. -/
def call [R : Runner] (alg : AlgId) (args : List Val) : M Val := fun s =>
  let c : Call := ⟨alg, args⟩
  if R.isAsked alg || isAnswered s then ask c s else match tryAtOnce c s with
    | some (v, s) => .ok v (counted s)
    | none => ask c s

end NodeHost
