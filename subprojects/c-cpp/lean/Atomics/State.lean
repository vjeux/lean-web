import Std.Data.HashMap
import Std.Data.HashSet
import Atomics.Clock

/-!
# Atomic objects

C23 5.2.2.5 and 7.17.3.1, C++23 [intro.races] and [atomics.order]: all stores to an atomic object are in an order, its modification order, and a load can take its value from each of them that no rule forbids. So what an atomic object has is no value but all
that was ever stored in it, with who has read what.

Places and values are parameters: of a program in C or C++ these are the objects in memory and their bytes, and Rust has the same rules as C++. The two texts differ in which operations continue a release sequence, and in what they ask of the order of all
operations with `memory_order_seq_cst`.
-/

namespace Atomics

/-- Which text holds. -/
inductive Rules where
  /-- ISO/IEC 9899:2024. -/
  | c
  /-- ISO/IEC 14882:2024, and what refers to that or to C++20. -/
  | cpp
deriving DecidableEq, Repr, Inhabited

/-- C23 7.17.3.1p1/1, 7.17.3.1p1/2, C++23 [atomics.order]p1. -/
inductive Order where
  | relaxed
  | consume
  | acquire
  | release
  | acqRel
  | seqCst
deriving DecidableEq, Repr, Inhabited

namespace Order

/-- Whether a store with it is a release operation (C23 5.2.2.5p5/1, 5.2.2.5p5/3, 7.17.3.1p3, C++23 [atomics.order]p1/4). -/
def releases : Order → Bool
  | .release | .acqRel | .seqCst => true
  | _ => false

/-- Whether a load with it is an acquire operation (C23 7.17.3.1p4, C++23 [atomics.order]p1/6). -/
def acquires : Order → Bool
  | .acquire | .acqRel | .seqCst => true
  | _ => false

end Order

/-- What something gives to whom it synchronizes with. -/
structure Message where
  /-- What happens before it, and itself. -/
  clock : Clock := {}
  /-- What strongly happens before everything that is sequenced behind the one that gets it (C++23 [intro.races]p12/4): what is sequenced before something that simply happens before it. -/
  strong : Clock := {}
deriving DecidableEq, Repr, Inhabited

/-- What two of them give together. -/
def Message.join (a b : Message) : Message := ⟨a.clock.join b.clock, a.strong.join b.strong⟩

/-- An atomic operation, or a fence. -/
structure Event (Place : Type) where
  thread : Nat := 0
  /-- Its number among what its thread does. -/
  count : Nat := 0
  /-- What happens before it, and itself. -/
  clock : Clock := {}
  /-- What strongly happens before it, and itself (C++23 [intro.races]p12). -/
  strong : Clock := {}
  isSeqCst : Bool := false
  /-- None for a fence. -/
  place : Option Place := none
  /-- The store from which it takes its value, by the number of that. -/
  reads : Option Nat := none
  writes : Bool := false
  /-- What a store gives to whoever reads it, or something of the release sequence that it begins: as a release operation itself, or for a fence in front of it (C23 7.17.4.1p2, 7.17.4.1p3). -/
  gives : Option Message := none
deriving Repr, Inhabited

/-- C23 5.2.2.5p5/5: an atomic operation that reads and writes in one. -/
def Event.isUpdate {Place : Type} (own : Event Place) : Bool := own.writes && own.reads.isSome

/-- Something that was stored in an atomic object (C23 5.2.2.5p7). -/
structure Written (Value : Type) where
  /-- The number of the event; 0 for what the object had before all of them. -/
  event : Nat
  value : Value
  /-- The events that read it, and store nothing. -/
  readers : List Nat := []
deriving Repr, Inhabited

/-- Everything that was stored in an atomic object, in its modification order (C23 5.2.2.5p7, C++23 [intro.races]p4). -/
abbrev History (Value : Type) := Array (Written Value)

/-- What holds for the next thing that a thread does. -/
structure Knowledge where
  clock : Clock := {}
  strong : Clock := {}
  /-- What its last fence with release gives to those who read what it stores from there on. -/
  fence : Option Message := none
  /-- What a fence with acquire gets: from all that the thread has read (C23 7.17.4.1p2, 7.17.4.1p4). -/
  loaded : Message := {}
  /-- Its operations and its fences with `memory_order_seq_cst`, and the fences alone, the last one first. -/
  ordered : List Nat := []
  fences : List Nat := []
  /-- The number of its last fence with acquire among what it does. -/
  acquired : Nat := 0
deriving Repr, Inhabited

structure State (Place Value : Type) [BEq Place] [Hashable Place] where
  rules : Rules
  threads : Array Knowledge := #[{}]
  /-- The one with the number 0 is what was before all of them. -/
  events : Array (Event Place) := #[{ writes := true }]
  histories : Std.HashMap Place (History Value) := {}
  /-- Of two events with `memory_order_seq_cst` which one has to come before the other, by the numbers of the first ones. There is an order of all of them as long as these arrows have no circle. -/
  arrows : Std.HashMap Nat (List Nat) := {}
  count : Nat := 0

variable {Place Value : Type} [BEq Place] [Hashable Place]

instance : Inhabited (State Place Value) := ⟨{ rules := .c }⟩

namespace State

/-- An event by its number. -/
def event (state : State Place Value) (number : Nat) : Event Place := state.events.getD number {}

/-- What a thread knows. -/
def knowledge (state : State Place Value) (thread : Nat) : Knowledge := state.threads.getD thread {}

/-- Whether an event happens before what a clock is for. -/
def isKnown (state : State Place Value) (clock : Clock) (number : Nat) : Bool := let own := state.event number; clock.has own.thread own.count

/-- What was stored in an object; the value that it had before is there from the beginning (C23 5.2.2.5p7). -/
def history (state : State Place Value) (place : Place) (initial : Value) : History Value := (state.histories[place]?).getD #[{ event := 0, value := initial }]

/-! ## Which store a load can read -/

/-- The last store in the modification order that happens before something, or that was read by something that does: nothing in front of it can be read any more (C23 5.2.2.5p27, 5.2.2.5p31, C++23 [intro.races]p16, [intro.races]p18), and no store comes in front of it
(C23 5.2.2.5p25, 5.2.2.5p29, C++23 [intro.races]p15, [intro.races]p17). -/
def least (state : State Place Value) (history : History Value) (clock : Clock) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | i + 1 => match history[i]? with
      | some own => if state.isKnown clock own.event || own.readers.any (state.isKnown clock) then i else go i
      | none => go i
  go history.size

/-- Whether the store at a place of the modification order is one that reads, too. It always reads the one in front of it, so that nothing comes between them (C23 7.17.3.1p12, C++23 [atomics.order]p10). -/
def isUpdateAt (state : State Place Value) (history : History Value) (i : Nat) : Bool := (history[i]?).any fun own => (state.event own.event).isUpdate

/-- The stores that a load of a thread can read, by their places in the modification order, the last one first (C23 5.2.2.5p23, C++23 [intro.races]p14). For an operation that stores something, too, only those come into question behind which it can come itself. `dependency` is what is dependency-ordered before this load, and not before the rest of its thread (C23 5.2.2.5p15). -/
def readable (state : State Place Value) (thread : Nat) (place : Place) (initial : Value) (isUpdate : Bool := false) (dependency : Clock := {}) : List Nat :=
  let history := state.history place initial
  let first := state.least history ((state.knowledge thread).clock.join dependency)
  let all := ((List.range (history.size - first)).map (first + ·)).reverse
  if isUpdate then all.filter fun i => !state.isUpdateAt history (i + 1) else all

/-! ## Release sequences -/

/-- What one gets to know that reads a store: from each release operation in whose release sequence that is. In C this has what the same thread has stored behind it, too (C23 5.2.2.5p10), and in C++ only what reads and writes in one (C++23 [intro.races]p5). The
second clock is for those between two operations with `memory_order_seq_cst`, which strongly happen before one another (C++23 [intro.races]p12/3). -/
def given (state : State Place Value) (history : History Value) (i : Nat) : Message × Clock :=
  let rec go : Nat → Option Nat → Message × Clock → Message × Clock
    | 0, _, found => found
    | i + 1, only, found =>
      match history[i]? with
      | none => found
      | some own =>
        let event := state.event own.event
        let isIts := only.all (· = event.thread)
        let found := match isIts, event.gives with
          | true, some message => (found.1.join message, if event.isSeqCst then found.2.join event.strong else found.2)
          | _, _ => found
        if event.isUpdate then go i only found
        else if state.rules = .c && isIts && own.event ≠ 0 then go i (some event.thread) found
        else found
  go (i + 1) none ({}, {})

/-- Whether somebody has read something of a release sequence that a store of another thread would end if it came there. What that has synchronized with is settled (C23 5.2.2.5p10). -/
def isSettled (state : State Place Value) (history : History Value) (thread i : Nat) : Bool :=
  let isOf (owner j : Nat) : Bool := (history[j]?).any fun own => let event := state.event own.event; own.event ≠ 0 && (event.thread = owner || event.isUpdate)
  match state.rules, history[i]? with
  | .c, some next =>
    let owner := (state.event next.event).thread
    let rec go : Nat → Nat → Bool
      | 0, _ => false
      | fuel + 1, j => isOf owner j && ((history[j]?).any (fun own => own.readers.any fun reader => (state.event reader).thread ≠ owner) || (state.event ((history[j]?).map (·.event) |>.getD 0)).thread ≠ owner || go fuel (j + 1))
    owner ≠ thread && i ≠ 0 && isOf owner (i - 1) && go (history.size - i) i
  | _, _ => false

/-- Where a store of a thread can come in the modification order, by how many others are in front of it, the last place first (C23 7.17.3.1p11/1). -/
def positions (state : State Place Value) (thread : Nat) (place : Place) (initial : Value) (dependency : Clock := {}) : List Nat :=
  let history := state.history place initial
  let first := state.least history ((state.knowledge thread).clock.join dependency) + 1
  (((List.range (history.size + 1 - first)).map (first + ·)).reverse).filter fun i => !state.isUpdateAt history i && !state.isSettled history thread i

end State

end Atomics
