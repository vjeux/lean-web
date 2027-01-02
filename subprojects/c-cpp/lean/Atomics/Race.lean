import Atomics.Clock

/-!
# Data races

C23 5.2.2.5p4, 5.2.2.5p35 and C++23 [intro.races]p2, [intro.races]p21: two accesses to the same memory location by different threads, one of which changes it, and one of which isn't atomic, where neither happens before the other. A run does one thing after
the other, in an order in which everything comes behind what happens before it. So it is enough to ask of each access whether those that were before it in the run happen before it.
-/

namespace Atomics

/-- Accesses to one memory location: of each thread the last one of its kind, by the number of the thread and the number among what it does (C23 5.2.2.5p4, 5.2.2.5p35). -/
structure Accesses where
  writes : List (Nat × Nat) := []
  reads : List (Nat × Nat) := []
  atomicWrites : List (Nat × Nat) := []
  atomicReads : List (Nat × Nat) := []
deriving DecidableEq, Repr, Inhabited

/-- One access more, as the thing with this number that a thread does, which knows so much; or none if that is a data race (C23 5.2.2.5p35/1). -/
def Accesses.note (own : Accesses) (isAtomic isWrite : Bool) (thread number : Nat) (clock : Clock) : Option Accesses :=
  let isBefore (other : Nat × Nat) : Bool := other.1 = thread || clock.has other.1 other.2
  let add (all : List (Nat × Nat)) : List (Nat × Nat) := (thread, number) :: all.filter (·.1 ≠ thread)
  let hasRace := !own.writes.all isBefore || (isWrite && !own.reads.all isBefore) || (!isAtomic && !own.atomicWrites.all isBefore) || (!isAtomic && isWrite && !own.atomicReads.all isBefore)
  if hasRace then none
  else some <| match isAtomic, isWrite with
    -- What happens before this one happens before everything that this one happens before.
    | false, true => { writes := add [] }
    | false, false => { own with reads := add own.reads }
    | true, true => { own with atomicWrites := add own.atomicWrites }
    | true, false => { own with atomicReads := add own.atomicReads }

end Atomics
