import Atomics.Arrows

/-!
# What threads do

Loads, stores, operations that do both, fences, and what threads give to one another by other means: when one begins, ends, or unlocks something. Each of them gives a new state; none, where the order of the operations with `memory_order_seq_cst` that the text asks for
couldn't exist behind it, so that this is no execution.
-/

namespace Atomics

namespace State

variable {Place Value : Type} [BEq Place] [Hashable Place]

/-- What one thread knows becomes something else. -/
def modifyThread (state : State Place Value) (thread : Nat) (change : Knowledge → Knowledge) : State Place Value :=
  { state with threads := state.threads.modify thread change }

/-- An operation of a thread on an object: it reads the store at a place of the modification order, or none, and comes into that order at a place with a value, or doesn't. The result has what it knows, which is for what it does to the
memory location. With `memory_order_consume` it gets nothing that holds for the rest of its thread: what it reads gives a message, which is for what its value goes to (`consumed`), and comes back as `dependency` (C23 5.2.2.5p15,
7.17.3.1p2). -/
def act (state : State Place Value) (thread : Nat) (place : Place) (initial : Value) (order : Order) (reads : Option Nat) (writes : Option (Nat × Value)) (dependency : Message := {}) : Option (State Place Value × Clock) :=
  let depends := !dependency.clock.counts.isEmpty
  let number := state.events.size
  let history := state.history place initial
  let own := state.knowledge thread
  let clock := own.clock.tick thread
  let isSeqCst := order = .seqCst
  let (message, direct) := match reads with
    | some i => state.given history i
    | none => ({}, {})
  -- C23 5.2.2.5p11/2, C++23 [atomics.order]p2
  let acquired : Message := if order.acquires then message else {}
  let strong := (own.strong.join ⟨Array.replicate thread 0 ++ #[clock.count thread]⟩).join (if isSeqCst then direct else {})
  let after := clock.join acquired.clock
  let later := (own.strong.join acquired.strong).join after.before
  -- What is dependency-ordered before this one is so for this one, and for whom it synchronizes with (C23 5.2.2.5p16).
  let known := if depends then after.join dependency.clock else after
  let gives : Option Message := if writes.isNone then none else if order.releases then some ⟨known, if depends then later.join dependency.strong else later⟩ else own.fence
  let event : Event Place := { thread, count := clock.count thread, clock := known, strong, isSeqCst, place := some place, reads := reads.bind fun i => (history[i]?).map (·.event), writes := writes.isSome, gives }
  let history := match reads, writes with
    | _, some (i, value) => history.insertIdxIfInBounds i { event := number, value }
    | some i, none => history.modify i fun store => { store with readers := number :: store.readers }
    | none, none => history
  let state : State Place Value := { state with events := state.events.push event, histories := state.histories.insert place history }
  let state := state.modifyThread thread fun own => { own with clock := after, strong := strong.join later, loaded := if reads.isSome then own.loaded.join message else own.loaded, ordered := if isSeqCst then number :: own.ordered else own.ordered }
  let i := match writes, reads with
    | some (i, _), _ => i
    | none, some i => i
    | none, none => 0
  let arrows := if state.rules = .c then state.arrowsOfC number history i else state.arrowsOfCpp number history i
  (state.withArrows number arrows).map (·, known)

/-- What a load with `memory_order_consume` gets for what its value goes to (C23 5.2.2.5p15/1, 5.2.2.5p15/2, 7.17.3.1p5). -/
def consumed (state : State Place Value) (place : Place) (initial : Value) (i : Nat) : Message := (state.given (state.history place initial) i).1

/-! ## Loads of what comes later

Nothing forbids a load to take its value from a store that is done later in the run, as long as that doesn't happen behind it, and its value doesn't come from that of the load (C23 7.17.3.1p13, C++23 [atomics.order]p8). Such a load is open until that store is there. -/

/-- A load of a store that is still to come: an event that reads nothing yet (C23 7.17.3.1p13). -/
def promise (state : State Place Value) (thread : Nat) (place : Place) (isSeqCst : Bool) (dependency : Message := {}) : State Place Value × Nat × Clock :=
  let number := state.events.size
  let own := state.knowledge thread
  let clock := own.clock.tick thread
  let known := clock.join dependency.clock
  let strong := own.strong.join ⟨Array.replicate thread 0 ++ #[clock.count thread]⟩
  let event : Event Place := { thread, count := clock.count thread, clock := known, strong, isSeqCst, place := some place }
  ({ (state.modifyThread thread fun own => { own with clock, strong, ordered := if isSeqCst then number :: own.ordered else own.ordered }) with events := state.events.push event }, number, known)

/-- An open load takes its value from a store that is there now, at a place of the modification order. None if it can't: the load happens before it, or something behind the load has read or written what is in front of that store, or what it reads would synchronize with the load
or with a fence behind it. That would happen before the load, and a run in which it is done first has the same execution (C23 5.2.2.5p25 to 5.2.2.5p31). -/
def keepPromise (state : State Place Value) (load : Nat) (place : Place) (initial : Value) (i : Nat) (isSynchronizing : Bool) : Option (State Place Value) :=
  let history := state.history place initial
  let own := state.event load
  match history[i]? with
  | none => none
  | some store =>
    let isBehind (other : Nat) : Bool := state.isKnown (state.event other).clock load
    let isLate := isBehind store.event
    let isPassed := (eventsBelow history i).any fun other => other ≠ 0 && isBehind other
    let isOver := i < state.least history own.clock
    let message := (state.given history i).1
    let synchronizes := !message.clock.counts.isEmpty && (isSynchronizing || own.count < (state.knowledge own.thread).acquired)
    if isLate || isPassed || isOver || synchronizes then none
    else
      let state := state.modifyThread own.thread fun own => { own with loaded := own.loaded.join message }
      let state : State Place Value := { state with events := state.events.modify load ({ · with reads := some store.event }), histories := state.histories.insert place (history.modify i fun store => { store with readers := load :: store.readers }) }
      -- Everything can have something behind it already, so that each arrow is looked at.
      let history := state.history place initial
      state.withArrows state.events.size (if state.rules = .c then state.arrowsOfC load history i else state.arrowsOfCpp load history i)

/-- The value of a store at a place of the modification order (C23 5.2.2.5p7). -/
def valueAt (state : State Place Value) (place : Place) (initial : Value) (i : Nat) : Value := (((state.history place initial)[i]?).map (·.value)).getD initial

/-- Whether a store with so many others in front of it is the last one (C23 5.2.2.5p7). -/
def isLast (state : State Place Value) (place : Place) (initial : Value) (i : Nat) : Bool := (state.history place initial).size ≤ i

/-- C23 5.2.2.5p5/4, 7.17.4.2p2, C++23 [atomics.fences]p5 -/
def fence (state : State Place Value) (thread : Nat) (order : Order) : Option (State Place Value) :=
  if order = .relaxed then some state
  else
    let number := state.events.size
    let own := state.knowledge thread
    let clock := own.clock.tick thread
    let isSeqCst := order = .seqCst
    let acquired : Message := if order.acquires || order = .consume then own.loaded else {}
    let after := clock.join acquired.clock
    let strong := own.strong.join ⟨Array.replicate thread 0 ++ #[clock.count thread]⟩
    let later := (own.strong.join acquired.strong).join after.before
    let event : Event Place := { thread, count := clock.count thread, clock := after, strong, isSeqCst }
    let state : State Place Value := { state with events := state.events.push event }
    let state := state.modifyThread thread fun own =>
      { own with
        clock := after, strong := strong.join later, fence := if order.releases then some ⟨after, later⟩ else own.fence, acquired := if order.acquires || order = .consume then clock.count thread else own.acquired
        ordered := if isSeqCst then number :: own.ordered else own.ordered, fences := if isSeqCst then number :: own.fences else own.fences }
    if !isSeqCst then some state
    else state.withArrows number (if state.rules = .c then state.arrowsOfCFence number else state.arrowsOfCppFence number)

/-- What a thread gives to another one that it synchronizes with by something else than an atomic object. Everything that it does from here on isn't in it (C23 5.2.2.5p11/1). -/
def give (state : State Place Value) (thread : Nat) : State Place Value × Message :=
  let own := state.knowledge thread
  let clock := own.clock.tick thread
  (state.modifyThread thread fun own => { own with clock }, ⟨clock, own.strong.join clock.before⟩)

/-- A thread gets what another one gives to it (C23 5.2.2.5p11). -/
def take (state : State Place Value) (thread : Nat) (message : Message) : State Place Value :=
  state.modifyThread thread fun own => { own with clock := own.clock.join message.clock, strong := own.strong.join message.strong }

/-- A new thread, which begins behind what one has done that makes it (C23 7.28.5.1p2/4). -/
def fork (state : State Place Value) (thread : Nat) : State Place Value × Nat :=
  let (state, message) := state.give thread
  ({ state with threads := state.threads.push { clock := message.clock, strong := message.strong } }, state.threads.size)

/-- An object isn't there any more as an atomic one: something else was written into its bytes, or it is over. -/
def forget (state : State Place Value) (place : Place) : State Place Value := { state with histories := state.histories.erase place }

end State

end Atomics
