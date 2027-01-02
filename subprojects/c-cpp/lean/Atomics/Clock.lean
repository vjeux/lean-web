/-!
# What one thread knows of the others

Everything that a thread does has a number among what it does, in the order in which that is sequenced. What happens before something is, of each thread, all that it did up to some number (C23 5.2.2.5p16, 5.2.2.5p18, C++23 [intro.races]p9,
[intro.races]p10): for what is sequenced before one of these happens before it, too.
-/

namespace Atomics

/-- So many things of each thread, by the numbers of the threads: the first ones that it did (C23 5.2.2.5p18). -/
structure Clock where
  counts : Array Nat := #[]
deriving DecidableEq, Repr, Inhabited

namespace Clock

/-- How many things of a thread are among them. -/
def count (own : Clock) (thread : Nat) : Nat := own.counts.getD thread 0

/-- Whether what a thread did as its thing with this number is among them. What was there before all threads has the number 0 (C23 5.2.2.5p18). -/
def has (own : Clock) (thread number : Nat) : Bool := number ≤ own.count thread

/-- All that is in one of two (C23 5.2.2.5p16/1 to 5.2.2.5p16/4). -/
def join (a b : Clock) : Clock :=
  let joined (long short : Array Nat) : Clock := ⟨long.mapIdx fun i n => max n (short.getD i 0)⟩
  if a.counts.size < b.counts.size then joined b.counts a.counts else joined a.counts b.counts

/-- Whether all of one is in the other. -/
def isWithin (a b : Clock) : Bool := (List.range a.counts.size).all fun i => a.count i ≤ b.count i

/-- One thing more of a thread. -/
def tick (own : Clock) (thread : Nat) : Clock :=
  let counts := own.counts ++ Array.replicate (thread + 1 - own.counts.size) 0
  ⟨counts.modify thread (· + 1)⟩

/-- All but the last one of each thread: what is sequenced before one of them (C23 5.2.2.4p3/2). -/
def before (own : Clock) : Clock := ⟨own.counts.map (· - 1)⟩

end Clock

end Atomics
