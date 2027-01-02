/-!
# Numbers that a random bit generator gave

Nothing here draws a number (spec 063 FR14). An algorithm that asks a random bit generator for bits takes them from a list, in the order in which it asks: the answers of
the generator, one after the other. Where a text says to go to a step that asks again, the algorithm takes the next one.
-/

namespace Crypto

/-- What an algorithm computes that takes numbers from a list: the result and the numbers that are left, or `none` when the list ends before the algorithm does, or has a number
with more bits than were asked for. -/
abbrev Draws := StateT (List Nat) Option

namespace Draws

variable {α : Type}

/-- The next number, of so many bits. -/
def bits (count : Nat) : Draws Nat := fun
  | n :: rest => if n < 2 ^ count then some (n, rest) else none
  | [] => none

/-- The first result of a step that is one, in at most `fuel` rounds. -/
def againWithin (step : Draws (Option α)) : (fuel : Nat) → Draws α
  | 0 => fun _ => none
  | fuel + 1 => do
    match ← step with
    | some a => pure a
    | none => againWithin step fuel

/-- The first result of a step that is one. Each round takes a number at least, so that there are no more rounds than numbers. -/
def again (step : Draws (Option α)) : Draws α := fun draws => againWithin step (draws.length + 1) draws

/-- The next number of so many bits that a condition holds for: another one is drawn otherwise. -/
def bitsWith (count : Nat) (holds : Nat → Bool) : Draws Nat :=
  again do
    let n ← bits count
    pure (if holds n then some n else none)

/-- What an algorithm computes from these numbers, whatever it leaves of them. -/
def from? (draws : List Nat) (algorithm : Draws α) : Option α := (algorithm draws).map (·.1)

end Draws

end Crypto
