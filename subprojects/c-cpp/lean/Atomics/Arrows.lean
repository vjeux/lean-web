import Atomics.State

/-!
# The order of all operations with `memory_order_seq_cst`

C23 7.17.3.1p6 to 7.17.3.1p11 and C++23 [atomics.order]p3, [atomics.order]p4: there is one total order of them that agrees with some others. No run says what that order is. It says of each new event which ones must come before it and which ones behind it, and as long as these
arrows have no circle there is such an order.

An object has its stores in the modification order, and behind each store those that read it. In C++ an event is coherence-ordered before another one of the same object when it comes before that in this row, and isn't in the same group of readers.
-/

namespace Atomics

namespace State

variable {Place Value : Type} [BEq Place] [Hashable Place]

/-- Of each thread the last one of some events that are among those of a clock. `own` has them, the last one first (C23 5.2.2.5p18). -/
def lastOf (state : State Place Value) (own : Knowledge → List Nat) (clock : Clock) (without : Nat) : List Nat :=
  state.threads.toList.filterMap fun thread => (own thread).find? fun number => number ≠ without && state.isKnown clock number

/-- The last fence of its thread in front of an event, and the first one behind it (C23 7.17.4.1p1). -/
def fenceBefore (state : State Place Value) (number : Nat) : Option Nat :=
  let own := state.event number
  (state.knowledge own.thread).fences.find? fun other => (state.event other).count < own.count
def fenceBehind (state : State Place Value) (number : Nat) : Option Nat :=
  let own := state.event number
  ((state.knowledge own.thread).fences.takeWhile fun other => own.count < (state.event other).count).getLast?

/-- The nearest group below a place in which something holds for an event, and which ones these are: first the readers of each store, and then the store. -/
def nearestBelow (history : History Value) (holds : Nat → Bool) : Nat → List Nat
  | 0 => []
  | i + 1 => match history[i]? with
    | none => nearestBelow history holds i
    | some own => match own.readers.filter holds with
      | [] => if holds own.event then [own.event] else nearestBelow history holds i
      | found => found

/-- The same above a place. -/
def nearestAbove (history : History Value) (holds : Nat → Bool) (i : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | fuel + 1, i => match history[i]? with
      | none => []
      | some own =>
        if holds own.event then [own.event]
        else match own.readers.filter holds with
          | [] => go fuel (i + 1)
          | found => found
  go (history.size - i) i

/-- The first store from a place on for which something holds (C23 5.2.2.5p7). -/
def storeFrom (history : History Value) (holds : Nat → Bool) (i : Nat) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, i => match history[i]? with
      | none => none
      | some own => if holds own.event then some own.event else go fuel (i + 1)
  go (history.size - i) i

/-- All stores from a place on, and all of them in front of it, with their readers. -/
def storesFrom (history : History Value) (i : Nat) : List Nat := (history.toList.drop i).map (·.event)
def eventsFrom (history : History Value) (i : Nat) : List Nat := (history.toList.drop i).flatMap fun own => own.event :: own.readers
def eventsBelow (history : History Value) (i : Nat) : List Nat := (history.toList.take i).flatMap fun own => own.event :: own.readers

/-- Whether there is any fence with `memory_order_seq_cst` (C23 7.17.3.1p9). -/
def hasFences (state : State Place Value) : Bool := state.threads.any fun thread => !thread.fences.isEmpty

/-! ## C -/

/-- What C asks of the order for an event that is at a place of the modification order, or reads what is there. Of a load that reads a store which isn't in the order, the text only looks at the last store in front of it; here none at all may be in front of it that the one it reads
happens before. -/
def arrowsOfC (state : State Place Value) (number : Nat) (history : History Value) (i : Nat) : List (Nat × Nat) :=
  let own := state.event number
  let isOrdered (other : Nat) : Bool := (state.event other).isSeqCst
  let next := storeFrom history isOrdered (i + 1)
  let previous := storeFrom (history.extract 0 i).reverse isOrdered 0
  let ordered : List (Nat × Nat) :=
    if !own.isSeqCst then []
    else
      -- C23 7.17.3.1p6/1: as “happens before” has it, and the modification order.
      (state.lastOf (·.ordered) own.clock number).map (·, number) ++
      if own.writes then
        (previous.toList.map (·, number)) ++ (next.toList.map (number, ·)) ++
        -- C23 7.17.3.1p6/2 to 7.17.3.1p6/4, for the loads that have been.
        let rec go : Nat → Bool → List (Nat × Nat)
          | 0, _ => []
          | j + 1, isNearest => match history[j]? with
            | none => []
            | some store =>
              let isIn := isOrdered store.event
              let readers := if store.readers.isEmpty || !(if isIn then isNearest else state.isKnown own.clock store.event) then [] else store.readers.filter fun reader => isOrdered reader && !state.isKnown own.clock reader
              readers.map (·, number) ++ go j (isNearest && !isIn)
        go i true
      else
        match (history[i]?).map (·.event) with
        | none => []
        | some store =>
          if isOrdered store then (store, number) :: next.toList.map (number, ·)
          else ((storeFrom history (fun other => isOrdered other && state.isKnown (state.event other).clock store) (i + 1)).toList).map (number, ·)
  if !state.hasFences then ordered
  else
    let fence := state.fenceBefore number
    let behind := (storesFrom history (i + 1)).filterMap state.fenceBehind
    ordered
    -- C23 7.17.3.1p9, 7.17.3.1p11/3
    ++ (match fence, next with | some fence, some next => [(fence, next)] | _, _ => [])
    -- C23 7.17.3.1p10, 7.17.3.1p11/2
    ++ (if own.isSeqCst then behind.map (number, ·) else [])
    -- C23 7.17.3.1p11/4
    ++ (match fence with | some fence => if own.writes then behind.map (fence, ·) else [] | none => [])
    -- The same where the new one is the later store.
    ++ (if own.isSeqCst && own.writes then ((eventsBelow history i).filterMap state.fenceBefore).eraseDups.map (·, number) else [])

/-- The same for a fence: for all that its thread has stored before it. -/
def arrowsOfCFence (state : State Place Value) (number : Nat) : List (Nat × Nat) :=
  let own := state.event number
  let isOrdered (other : Nat) : Bool := (state.event other).isSeqCst
  (state.lastOf (·.ordered) own.clock number).map (·, number) ++
  state.histories.toList.flatMap fun (_, history) =>
    match ((history.toList.zipIdx).filter fun (store, _) => store.event ≠ 0 && (state.event store.event).thread = own.thread).getLast? with
    | none => []
    | some (_, i) =>
      -- C23 7.17.3.1p10, 7.17.3.1p11/2, and 7.17.3.1p11/4
      let below := eventsBelow history i
      let stores := (history.toList.take i).map (·.event)
      (((below.filter isOrdered) ++ stores.filterMap state.fenceBefore).eraseDups.filter (· ≠ number)).map (·, number)

/-! ## C++ -/

/-- What C++ asks (C++23 [atomics.order]p4). -/
def arrowsOfCpp (state : State Place Value) (number : Nat) (history : History Value) (i : Nat) : List (Nat × Nat) :=
  let own := state.event number
  let isOrdered (other : Nat) : Bool := (state.event other).isSeqCst
  let stands : Nat → Bool := fun other => isOrdered other && other ≠ number
  -- The store that it reads comes before it; the other readers of that are beside it.
  let below := if own.writes then nearestBelow history stands i
    else match (history[i]?).map (·.event) with
      | some store => if isOrdered store then [store] else nearestBelow history stands i
      | none => []
  let above := nearestAbove history stands (i + 1)
  let ordered := if own.isSeqCst then (state.lastOf (·.ordered) own.strong number).map (·, number) ++ below.map (·, number) ++ above.map (number, ·) else []
  if !state.hasFences then ordered
  else
    let before := state.lastOf (·.fences) own.clock number
    let fencesBehind (other : Nat) : List Nat := state.threads.toList.filterMap fun thread => (thread.fences.takeWhile fun fence => state.isKnown (state.event fence).clock other).getLast?
    let behind := ((eventsFrom history (i + 1)).flatMap fencesBehind).eraseDups
    let lower := if own.writes then eventsBelow history i else (history[i]?).toList.map (·.event) ++ eventsBelow history i
    let front := (lower.flatMap fun other => state.lastOf (·.fences) (state.event other).clock number).eraseDups
    ordered
    -- C++23 [atomics.order]p4/4
    ++ (if own.isSeqCst then behind.map (number, ·) else [])
    -- C++23 [atomics.order]p4/5
    ++ (if own.isSeqCst then front.map (·, number) else []) ++ (before.flatMap fun fence => above.map (fence, ·))
    -- C++23 [atomics.order]p4/6
    ++ (before.flatMap fun fence => (behind.filter (· ≠ fence)).map (fence, ·))

def arrowsOfCppFence (state : State Place Value) (number : Nat) : List (Nat × Nat) :=
  let own := state.event number
  let isOrdered (other : Nat) : Bool := (state.event other).isSeqCst
  (state.lastOf (·.ordered) own.strong number).map (·, number) ++
  state.histories.toList.flatMap fun (_, history) =>
    -- The highest event that happens before the fence, and everything below it.
    let rec go : Nat → List Nat
      | 0 => []
      | i + 1 => match history[i]? with
        | none => []
        | some store =>
          if store.readers.any (state.isKnown own.clock) then store.event :: eventsBelow history i
          else if state.isKnown own.clock store.event then eventsBelow history i
          else go i
    let below := go history.size
    ((below.filter isOrdered ++ below.flatMap fun other => state.lastOf (·.fences) (state.event other).clock number).eraseDups.filter (· ≠ number)).map (·, number)

/-! ## Circles -/

/-- Whether one comes along the arrows from some events to another one. -/
def reaches (arrows : Std.HashMap Nat (List Nat)) (target : Nat) : Nat → List Nat → Std.HashSet Nat → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | fuel + 1, first :: rest, seen =>
    if first = target then true
    else if seen.contains first then reaches arrows target fuel rest seen
    else reaches arrows target fuel ((arrows[first]?).getD [] ++ rest) (seen.insert first)

/-- The state with some arrows more, or none if there is no order any more. An arrow to the new event closes no circle as long as none goes out from it. -/
def withArrows (state : State Place Value) (number : Nat) (new : List (Nat × Nat)) : Option (State Place Value) :=
  let new := new.filter fun (a, b) => a ≠ 0 && b ≠ 0
  let arrows := new.foldl (fun (arrows : Std.HashMap Nat (List Nat)) (a, b) => arrows.insert a (b :: (arrows[a]?).getD [])) state.arrows
  let count := state.count + new.length
  let isCircular := new.any fun (a, b) => a = b || (b ≠ number && reaches arrows a (2 * count + 2) [b] {})
  if isCircular then none else some { state with arrows, count }

end State

end Atomics
