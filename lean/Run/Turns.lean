import Std.Data.HashSet
import Ecma.Machine.Again
import Host.Test.Laws
import Run.Reached

/-!
# Agents take turns

How the runner runs the agents of a test: each goes on until it has to wait for something, or until its turn is over, and
then the next one does. A turn is a run in which every step was chosen (`Cluster.turn_reaches`, spec 013 FR6), and the
choices that an operation asks for are always ones that it allows (`need_exact`).

The time is made up. It moves on with every step, and when all agents wait it jumps to the first moment that one of them
waits for. So a test that waits for ten seconds takes none, and the same files give the same run.

Nearly everything that a step makes is never looked at again, and memory would run out long before time does. So from time to time the runner
lets go of all that the run can't reach any more (`Live.drop`). That is the same state (`Again.forget_state`): what is asked for after all is
computed again, from the start of the request. It should never come to that, so an answer says how often it did.
-/

namespace Run

open Ecma Ecma.Machine Host

variable {M : Model}

/-- The test host, as the machine sees it. -/
abbrev TestHost (M : Model) : HostOps M := (Host.Test.environment M).toOps

/-- The state of a run: the cluster, and how many nanoseconds its time has jumped. -/
structure Conf (M : Model) where
  cluster : Cluster (TestHost M)
  jumped : Nat := 0

namespace Conf

abbrev store (c : Conf M) : M.Store := c.cluster.store
abbrev host (c : Conf M) : Host.Test.State M := c.cluster.host
abbrev steps (c : Conf M) : Nat := c.cluster.steps
abbrev ledger (c : Conf M) : Ledger := c.host.ledger

end Conf

/-- The time after so many steps, in nanoseconds: every run starts at the same moment, and a step takes a microsecond. -/
def time (steps jumped : Nat) : Nat := 1700000000000000000 + 1000 * steps + jumped

/-- A random number for `Math.random`, from the number of the step (splitmix64). -/
def randomBits (steps : Nat) : UInt64 :=
  let z := (steps.toUInt64 + 1) * 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- How many steps an agent takes before the next one goes on, when there are several. -/
def turnSteps : Nat := 1000

/-! ## Pieces of a run -/

/-- How a piece of a run ended. -/
inductive Paused (M : Model) where
  /-- The agent's algorithm returned. -/
  | done (v : Value M)
  | stop (why : Stop)
  | outOfSteps
  /-- The next step needs something from outside; without a need it asks for a choice that no operation has. -/
  | needs (what : Option Host.Test.Need)
  /-- The agent is over, or another one is in the middle of an event. -/
  | cannotGoOn

/-- What came of the agent `k`, whose run ended so, for the others and the runner. -/
def pausedAt (P : Machine.Program) (agents : List (Agent M)) (jumped k : Nat) : RunResult M (TestHost M) → Paused M × Conf M
  | .done v c _ => (.done v, ⟨Cluster.put agents k c, jumped⟩)
  | .stop why c _ => (.stop why, ⟨Cluster.put agents k c, jumped⟩)
  | .outOfSteps c _ => (.outOfSteps, ⟨Cluster.put agents k c, jumped⟩)
  | .needsChoice c =>
    let what := (nextCall P c).map fun (alg, args) => Host.Test.need alg args c.store c.host
    (.needs what, ⟨Cluster.put agents k c, jumped⟩)

/-- Run the agent `k` until the run has taken `last` steps, and `past` more, or it needs something. -/
def piece (P : Machine.Program) (last k : Nat) (choices : List Choice) (c : Conf M) (past : Nat := 0) : Paused M × Conf M :=
  match c with
  | ⟨C, jumped⟩ =>
    let agents := C.agents
    match Cluster.config (Host.Test.agents M) C k with
    | none => (.cannotGoOn, ⟨C, jumped⟩)
    | some c => pausedAt P agents jumped k (Machine.run (last - c.steps + past) P (TestHost M) c choices)

/-- What else comes of a piece that keeps the texts that the run has parsed. -/
structure Left (M : Model) (P : Machine.Program) where
  paused : Paused M
  trees : Trees M P.parser
  /-- How many steps the piece went on past its end, in the middle of a walk. -/
  past : Nat

/-- The same with the texts that the run has parsed, which the next piece gets. Where the end of the piece is in the middle of a walk, it goes on to the end of that, but not past `most` steps of the run: an
activation for each node that the walk is in would stay in memory otherwise. -/
def keepingPiece (P : Machine.Program) (last most k : Nat) (choices : List Choice) (trees : Trees M P.parser) (c : Conf M) : Left M P × Conf M :=
  match c with
  | ⟨C, jumped⟩ =>
    let agents := C.agents
    match Cluster.config (Host.Test.agents M) C k with
    | none => (⟨.cannotGoOn, trees, 0⟩, ⟨C, jumped⟩)
    | some c => match Machine.runKeeping (last - c.steps) (most - last) P (TestHost M) trees c choices with
      | (r, trees, past) => match pausedAt P agents jumped k r with
        | (paused, c) => (⟨paused, trees, past⟩, c)

/-- spec 011 FR19, FR15, spec 002 FR3: whatever texts are kept, such a piece is a piece of the run. -/
theorem keepingPiece_is_a_piece (P : Machine.Program) (last most k : Nat) (choices : List Choice) (trees : Trees M P.parser) (c : Conf M) :
    ((keepingPiece P last most k choices trees c).1.paused, (keepingPiece P last most k choices trees c).2) =
      piece P last k choices c (keepingPiece P last most k choices trees c).1.past := by
  obtain ⟨C, jumped⟩ := c
  unfold keepingPiece piece
  simp only
  split
  · rfl
  · next c _ => rw [← (Machine.runKeeping_eq (last - c.steps) (most - last) P (TestHost M) trees c choices).1]

/-- The same with notes about the steps on its way. -/
def notedPiece (P : Machine.Program) (last k : Nat) (choices : List Choice) (notes : Reached.Notes) (c : Conf M) : (Paused M × Reached.Notes) × Conf M :=
  match c with
  | ⟨C, jumped⟩ =>
    let agents := C.agents
    match Cluster.config (Host.Test.agents M) C k with
    | none => ((.cannotGoOn, notes), ⟨C, jumped⟩)
    | some c => match Reached.noting (Reached.Notes.add P) (last - c.steps) P c choices notes with
      | (r, notes) => match pausedAt P agents jumped k r with
        | (paused, c) => ((paused, notes), c)

/-- spec 010 FR8, spec 002 FR3: with notes a piece of a run is the same piece. -/
theorem notedPiece_is_the_piece (P : Machine.Program) (last k : Nat) (choices : List Choice) (notes : Reached.Notes) (c : Conf M) :
    ((notedPiece P last k choices notes c).1.1, (notedPiece P last k choices notes c).2) = piece P last k choices c := by
  obtain ⟨C, jumped⟩ := c
  unfold notedPiece piece
  simp only
  split
  · rfl
  · next c _ => rw [Nat.add_zero, ← Reached.noting_is_the_run (Reached.Notes.add P) P (last - c.steps) c choices notes]

/-! ## What stays in memory -/

/-- How often a state had to be computed again, in this process. -/
initialize recomputations : IO.Ref Nat ← IO.mkRef 0

private unsafe def countedUnsafe {α : Type} (f : Unit → α) : Unit → α := fun u =>
  unsafeBaseIO do
    recomputations.modify (· + 1)
    return f u

/-- `f`. When compiled code calls it, `recomputations` counts that. -/
@[implemented_by countedUnsafe]
def counted {α : Type} (f : Unit → α) : Unit → α := f

/-- What the test host has of the program's values, for whatever agent. The pattern names every field of its state, so that a new one has to be
thought of here. Those that are left out have no value of the program: the ledger keeps errors and effects as text and numbers. -/
def valuesOf (s : Host.Test.State M) : List (Value M) :=
  let ofJob (j : PendingJob M) : List (Value M) := [j.job, j.realm, j.scriptOrModule]
  match s with
  | ⟨_ledger, jobs, _reads, _reading, _running, resting, scripts, _begun, _left, waiting, tasks, timers, _timerCount, mail, reports⟩ =>
    match waiting with
    | ⟨lists, inside, _woken, _now⟩ =>
      jobs.flatMap ofJob ++ resting.flatMap (fun ⟨_cause, jobs, _reading⟩ => jobs.flatMap ofJob) ++ tasks.flatMap (fun t => ofJob t.2) ++
        timers.flatMap (fun t => ofJob t.job) ++ scripts.flatMap (fun ⟨sourceText, path, _past⟩ => [sourceText, path]) ++
        mail.flatMap (fun ⟨_agent, buffer, value, _cause, _past⟩ => [buffer, value]) ++ reports.map (fun ⟨text, _past⟩ => text) ++
        lists.flatMap (fun (block, _, wl) => [.record block, .record wl]) ++ inside.map fun x => .record x.1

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

/-- The addresses that a run can go on from, and where the search for them has been. `held` are the values that the runner itself has. -/
def rootsOf (held : List (Value M)) (c : Conf M) : Been × List Ref :=
  c.cluster.agents.foldl (fun acc a => a.frames.foldl (Frame.addRefsBy look) (acc.1, a.record :: a.context ++ acc.2))
    ((valuesOf c.host).foldl (Val.addRefsBy look) (held.foldl (Val.addRefsBy look) ({}, [])))

/-- How many activations there are, of all agents. -/
def activationsOf (c : Conf M) : Nat := c.cluster.agents.foldl (fun n a => n + a.frames.length) 0

/-- When a run lets go of values, and of which. -/
structure Dropping where
  /-- After how many steps. Without a number, it depends on how much stays. -/
  every : Option Nat := none
  /-- Of everything, also of what the run can still reach. That is computed again then, so a test sees that no answer depends on it. -/
  all : Bool := false

/-- The state of a run, with what it takes to compute it again, and the texts that it has parsed last. -/
structure Live (M : Model) (P : Machine.Program) where
  conf : Again (Conf M)
  trees : Trees M P.parser := []
  /-- After how many steps the run last let go of what it couldn't reach. -/
  dropped : Nat := conf.state.steps
  /-- How much there was to look at then: activations, parts of values that can be shared, and what stayed in the store (`Ops.forget`). -/
  stayed : Nat := 0

namespace Live

variable {P : Machine.Program}

abbrev state (r : Live M P) : Conf M := r.conf.state

/-- One change of the state. -/
def run {β : Type} (r : Live M P) (f : Conf M → β × Conf M) : β × Live M P :=
  match r with
  | { conf, trees, dropped, stayed } => match conf.run f with
    | (b, conf) => (b, { conf, trees, dropped, stayed })

/-- A piece of the run of agent `k`, which ends after `last` steps of the run, or in the middle of a walk after at most `most`. What computes the state again has no texts: then each of them is parsed again. -/
def piece (r : Live M P) (last most k : Nat) (choices : List Choice) : Paused M × Live M P :=
  match r with
  | { conf, trees, dropped, stayed } =>
    match conf.runAs (keepingPiece P last most k choices trees) (·.past) (fun past c => (Run.piece P last k choices c past).2)
      (fun c => congrArg Prod.snd (keepingPiece_is_a_piece P last most k choices trees c)) with
    | (⟨paused, trees, _⟩, conf) => (paused, { conf, trees, dropped, stayed })

/-- The same with notes about its steps. It parses every text again. -/
def notedPiece (r : Live M P) (last k : Nat) (choices : List Choice) (notes : Reached.Notes) : (Paused M × Reached.Notes) × Live M P :=
  match r with
  | { conf, trees, dropped, stayed } =>
    match conf.runAs (Run.notedPiece P last k choices notes) (fun _ => ()) (fun _ c => (Run.piece P last k choices c).2)
      (fun c => congrArg Prod.snd (notedPiece_is_the_piece P last k choices notes c)) with
    | (paused, conf) => (paused, { conf, trees, dropped, stayed })

/-- When the run lets go of values the next time. The search for what it can reach takes about a step's time for each thing that it looks at, so there
are eight times as many steps between two of them, and a million at least. -/
def dropsAt (d : Dropping) (r : Live M P) : Nat :=
  r.dropped + match d.every with
    | some n => max n 1
    | none => max 1000000 (8 * r.stayed)

/-- A state with another store. -/
def withStore (c : Conf M) (σ : M.Store) : Conf M := { c with cluster := { c.cluster with store := σ } }

theorem withStore_store (c : Conf M) : withStore c c.store = c := rfl

/-- Let go of what the run can't reach, if it is time for that. -/
def drop (d : Dropping) (held : List (Value M)) (r : Live M P) : Live M P :=
  if r.state.steps < r.dropsAt d then r else
    let steps := r.state.steps
    let activations := activationsOf r.state
    let (been, roots) := if d.all then ({}, []) else rootsOf held r.state
    match r with
    | { conf, trees, .. } =>
      match conf.forget (·.store) withStore withStore_store counted (fun _ => rfl) look been roots with
      | ((been, stayed), conf) => { conf, trees, dropped := steps, stayed := activations + been.size + stayed }

/-- spec 011 FR15, spec 002 FR3: letting go of values changes no state. -/
theorem state_drop (d : Dropping) (held : List (Value M)) (r : Live M P) : (r.drop d held).state = r.state := by
  obtain ⟨conf, trees, dropped, stayed⟩ := r
  unfold drop
  split
  · rfl
  · exact Again.forget_state (x := conf) (withStore := withStore) (h := withStore_store) (hw := fun _ => rfl)

end Live

/-- What a request says about its run. -/
structure Limits (M : Model) where
  /-- How many steps the whole request may take. -/
  budget : Nat
  dropping : Dropping := {}
  /-- The values that the runner has. -/
  held : List (Value M) := []

/-! ## Turns -/

/-- How a turn ended. -/
inductive Turn (M : Model) where
  | done (v : Value M)
  | stop (why : Stop)
  /-- Its steps are used up. -/
  | outOfSteps
  /-- The agent waits for a time, or, without one, for another agent. -/
  | waits (time : Option Nat)
  | cannotGoOn

/-- Run one agent until it has to wait or the run has taken `last` steps, and give it what it needs. -/
partial def turn (P : Machine.Program) (l : Limits M) (last k : Nat) (r : Live M P) (choices : List Choice) : IO (Turn M × Live M P) := do
  let r := r.drop l.dropping l.held
  let until_ := min last (r.dropsAt l.dropping)
  let (paused, r) ← match ← Reached.notes.modifyGet fun notes => (notes, none) with
    | none => pure (r.piece until_ last k choices)
    | some notes => match r.notedPiece until_ k choices notes with
      | ((paused, notes), r) => do Reached.notes.set (some notes); pure (paused, r)
  match paused with
  | .done v => return (.done v, r)
  | .stop why => return (.stop why, r)
  | .cannotGoOn => return (.cannotGoOn, r)
  | .outOfSteps => if r.state.steps ≥ last then return (.outOfSteps, r) else turn P l last k r []
  | .needs none => return (.stop (.unsupported n%"choice"), r)
  | .needs (some need) => match need with
    | .file read path =>
      let result ← try pure (.ok (← IO.FS.readBinFile path)) catch _ => pure (.error "ENOENT")
      turn P l last k r [.io read result]
    | .random => turn P l last k r [.random (randomBits r.state.steps)]
    -- a collection takes all that it can
    | .garbage objs => turn P l last k r [.collect objs]
    | .time t =>
      let now := time r.state.steps r.state.jumped
      if t ≤ now then turn P l last k r [.now now] else return (.waits (some t), r)
    | .others => return (.waits none, r)

/-- What came of a run of all agents. -/
inductive Ended (M : Model) where
  /-- The first agent's algorithm returned. -/
  | done (v : Value M)
  | stop (why : Stop)
  | outOfSteps
  /-- Every agent waits for another one. -/
  | allWait

/-- The earlier of two times, if there is any. -/
def earlier : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The first step of the agent `k`: why the run stops, if it does, or *none* when another agent is in the middle of an event. -/
def beginAgent (P : Machine.Program) (k : Nat) (c : Conf M) : Option (Option Stop) × Conf M :=
  match c with
  | ⟨C, jumped⟩ => match Cluster.step P (Host.Test.agents M) C k with
    | some (.next C) => (some none, ⟨C, jumped⟩)
    | some (.stop why C) => (some (some why), ⟨C, jumped⟩)
    | _ => (none, ⟨C, jumped⟩)

/-- Let the agents take turns, from the agent `k` on, until the algorithm of the first one returns. The last `waiting` agents
could not go on, the first of them at the time `wake`. -/
partial def takeTurns (P : Machine.Program) (l : Limits M) (r : Live M P) (k waiting : Nat) (wake : Option Nat) :
    IO (Ended M × Live M P) := do
  let count := 1 + ((Host.Test.agents M).started r.state.host).length
  if waiting ≥ count then
    match wake with
    | some t =>
      let r := (r.run fun c => ((), { c with jumped := c.jumped + (t - time c.steps c.jumped) })).2
      takeTurns P l r k 0 none
    | none => return (.allWait, r)
  else
    let k := if k < count then k else 0
    if k = r.state.cluster.agents.length then
      match r.run (beginAgent P k) with
      | (some none, r) => takeTurns P l r k 0 none
      | (some (some why), r) => return (.stop why, r)
      | (none, r) => takeTurns P l r (k + 1) (waiting + 1) wake
    else
      let first := r.state.steps
      let last := if count = 1 then l.budget else min l.budget (first + turnSteps)
      match ← turn P l last k r [] with
      | (.cannotGoOn, r) => takeTurns P l r (k + 1) (waiting + 1) wake
      | (.waits t, r) =>
        if r.state.steps > first then takeTurns P l r (k + 1) 1 t else takeTurns P l r (k + 1) (waiting + 1) (earlier wake t)
      | (.outOfSteps, r) => if r.state.steps ≥ l.budget then return (.outOfSteps, r) else takeTurns P l r (k + 1) 0 none
      | (.done v, r) => if k = 0 then return (.done v, r) else takeTurns P l r (k + 1) 0 none
      | (.stop why, r) => return (.stop why, r)

/-- The first agent calls an algorithm of the host, when the one before it has returned; or why it can't. -/
def call (P : Machine.Program) (alg : AlgId) (args : List (Value M)) (c : Conf M) : Option Stop × Conf M :=
  match c with
  | ⟨⟨agents, σ, s, n⟩, jumped⟩ => match agents with
    | [] => (some (.stuck alg 0 n%"no agent"), c)
    | a :: agents => match activate P alg args σ with
      | .ok (frame, σ) => (none, ⟨⟨{ a with frames := [frame] } :: agents, σ, s, n⟩, jumped⟩)
      | .error why => (some why, c)

/-- Whether the first agent only waits for a job, which is where a program is over that waits for nothing else. -/
def isIdle (P : Machine.Program) (c : Conf M) : Bool :=
  match Cluster.config (Host.Test.agents M) c.cluster 0 with
  | some conf => match nextCall P conf with
    | some (alg, _) => Nat.beq alg n%"HostTakeTask"
    | none => false
  | none => false

end Run
