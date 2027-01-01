import Ecma.Machine.Liveness
import EcmaEngine.GarbageTest

/-!
# Tests of executions that are oblivious to WeakRefs

A collection that a program can see runs inside of WeakRefDeref (`Lower.garbageCall?`). At that moment the call has begun, and an execution that is oblivious to what the WeakRef refers to returns
*undefined* from it. An execution in which only later calls do gives the object, which nothing else has.
-/

namespace EcmaEngine.LivenessTest

open Ecma Ecma.Notation Ecma.Machine Ecma.Machine.Liveness EcmaEngine.Test EcmaEngine.GarbageTest

/-- It asks a WeakRef to a new object for its target. Nothing else has the object. -/
def asking : Machine.Program :=
  lower { algs := .ofEntries (([Ecma.Gen.Es2026.«WeakRefDeref», Ecma.Gen.Es2026.«AddToKeptObjects»,
      { id := n%"HostEnqueueFinalizationRegistryCleanupJob", clause := n%"test", params := [{ name := n%"registry" }], body := .hostDefined },
      alg n%"NewWeakRef" [] [
        .let_ 1 n%"ref" (.prim .newObject [.list [.lit (.field n%"WeakRefTarget")]]),
        .set 2 (.field (var n%"ref") n%"WeakRefTarget") (.prim .newObject [.list []]),
        .return_ 3 (var n%"ref")],
      alg n%"Main" [] [.return_ 1 (.call n%"WeakRefDeref" [.call n%"NewWeakRef" []])]]).map fun (a : Alg) => (a.id, a)) } PrimTest.parser

/-- A host that collects whenever it is asked to, and takes everything or nothing. -/
def collecting : HostOps M where
  State := Nat
  Choice := Bool
  op := fun alg args => GarbageTest.host.op alg (match args with
    | [.bool _] => [.bool true]
    | _ => args)

/-- The configuration in which the run needs a choice for the first time. -/
def untilChoice (P : Machine.Program) (H : HostOps M) : Nat → Config M H → Option (Config M H)
  | 0, _ => none
  | n + 1, c => match step P H c with
    | .next c' => untilChoice P H n c'
    | .needs _ _ => some c
    | _ => none

/-- What the collection in `deref` offers to take, and the moment at which it asks. -/
def atChoice : Option (Config M collecting × List Ref) := match start asking collecting n%"Main" [] (0 : Nat) with
  | .error _ => none
  | .ok c => (untilChoice asking collecting 200 c).map fun c => (c, match nextCall asking c with
    | some (_, [.list garbage]) => Val.refsOfList (M.elems c.store garbage)
    | _ => [])

/-- Whether a value is one of these objects. -/
def isOne (S : List Ref) : Value M → Bool
  | .obj o => S.contains o
  | _ => false

/-- Whether no activation has one of them. -/
def nobodyHas (S : List Ref) (c : Config M collecting) : Bool := c.frames.all fun f => !f.refs.any S.contains

/-- spec 013 FR5 (§9.9.2): "the abstract operation WeakRefDeref of a WeakRef whose referent is an element of _S_ always returns *undefined*". One object is offered in the middle of a call, and no execution
that is oblivious to it gets to it from there, whatever is chosen. One that is oblivious to nothing does. The algorithm that collects has the object in a List, and not in its locals. -/
theorem a_call_that_has_begun_returns_undefined :
    atChoice.map (fun (c, S) => (S.length, always asking collecting (isOne S) [false, true] (nobodyHas S) 200 c, always asking collecting (isOne []) [false, true] (nobodyHas S) 200 c)) =
      some (1, true, false) := by decide +kernel

/-- spec 013 FR5: so it is of every such execution. -/
theorem nobody_gets_it_back : ∃ p, atChoice = some p ∧ p.2 ≠ [] ∧ ∀ cs d, ObliviousReaches asking collecting (isOne p.2 · = true) p.1 cs d → nobodyHas p.2 d = true := by
  obtain ⟨⟨c, S⟩, h, e⟩ := Option.map_eq_some_iff.1 a_call_that_has_begun_returns_undefined
  simp only [Prod.mk.injEq] at e
  have all : ∀ x : collecting.Choice, x ∈ ([false, true] : List collecting.Choice) := fun (x : Bool) => match x with
    | false => .head _
    | true => .tail _ (.head _)
  exact ⟨(c, S), h, (fun hn => by rw [show S = [] from hn] at e; cases e.1), fun _ _ => always_spec all e.2.1⟩

/-! ## What is refused -/

/-- A step of an execution in which only the calls that are still to come return *undefined*. -/
def laterOnly (S : List Ref) (c : Config M collecting) (x : Option Bool) : Option (Config M collecting) := match derefs asking (isOne S) c with
  | true => after asking collecting (isOne S) c x
  | false => after asking collecting (isOne []) c x

/-- Whether an execution by these steps in which nothing is taken comes to an activation that has one of them. -/
def givesBack (S : List Ref) : Nat → Config M collecting → Bool
  | 0, _ => false
  | n + 1, c => !nobodyHas S c || [none, some false].any fun x => match laterOnly S c x with
    | some c' => givesBack S n c'
    | none => false

/-- spec 005 FR13, spec 013 FR5: with these the call that has begun gives the object back. So it would be live, and a collection in `deref` could never take the target of its own WeakRef. -/
theorem refuses_only_later_calls : atChoice.map (fun (c, S) => givesBack S 200 c) = some true := by decide +kernel

end EcmaEngine.LivenessTest
