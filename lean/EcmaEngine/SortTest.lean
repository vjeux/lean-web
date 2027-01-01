import Ecma.Gen.Es2026.Clauses.OwnOperations
import EcmaEngine.PrimTest

/-!
# Tests of sorting

The standard leaves the comparisons of a sort to the implementation (SortIndexedProperties, §23.1.3.30.1), and a program can see
them, because the comparator is its own function. The steps of `SortItems` are V8's. The kernel runs them here on short Lists;
what they expect are the calls that V8 makes.
-/

namespace EcmaEngine.SortTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

/-- An operation that calls another one with its two parameters. -/
def passOn (id to : Name) : Alg :=
  { alg id [n%"items", n%"SortCompare"] [
      .return_ 1 (.returnIfAbrupt (.call to [var n%"items", var n%"SortCompare"]))] with completion := true }

/-- Sorts integers with the operation `by_`. The comparator writes down its two arguments, as one number with two digits. The
result is the sorted integers, and then the calls. -/
def sorting (id by_ : Name) (xs : List Int) : Alg :=
  { alg id [] [
      .let_ 1 n%"items" (.list (xs.map num)),
      .let_ 2 n%"calls" (.list []),
      .let_ 3 n%"SortCompare" (.closure false [{ name := n%"x" }, { name := n%"y" }] [n%"calls"] [
        .act 1 .append [.prim .add [.prim .mul [num 10, var n%"x"], var n%"y"], var n%"calls"],
        .return_ 2 (.prim .toNumber [.prim .sub [var n%"x", var n%"y"]])]),
      .perform 4 (.returnIfAbrupt (.call by_ [var n%"items", var n%"SortCompare"])),
      .return_ 5 (.prim .listConcat [var n%"items", var n%"calls"])] with completion := true }

def program : Machine.Program :=
  lower { algs := .ofEntries (([Ecma.Gen.Es2026.«SortItems», Ecma.Gen.Es2026.«SortHalves», Ecma.Gen.Es2026.«InsertEach»,
      Ecma.Gen.Es2026.«SortRuns», Ecma.Gen.Es2026.«FirstRun», Ecma.Gen.Es2026.«MergeRuns», Ecma.Gen.Es2026.«MergeTwo»,
      Ecma.Gen.Es2026.«Leap», Ecma.Gen.Es2026.«ComesBefore», Ecma.Gen.Es2026.«MergeUp», Ecma.Gen.Es2026.«MergeDown»,
      passOn n%"SortIndexedProperties" n%"SortItems",
      passOn n%"%Array.prototype.sort%" n%"SortIndexedProperties",
      passOn n%"%TypedArray.prototype.sort%" n%"SortIndexedProperties",
      passOn n%"%Array.prototype.toSorted%" n%"SortIndexedProperties",
      sorting n%"Five" n%"%Array.prototype.sort%" [3, 1, 2, 5, 4],
      sorting n%"Copied" n%"%Array.prototype.toSorted%" [3, 1, 2, 5, 4],
      sorting n%"Eight" n%"%Array.prototype.sort%" [3, 1, 2, 5, 4, 9, 7, 8],
      sorting n%"Descending" n%"%Array.prototype.sort%" [9, 8, 7, 6, 5, 4, 3, 2],
      sorting n%"Typed" n%"%TypedArray.prototype.sort%" [5, 3, 9, 1, 7, 2, 8]]).map fun (a : Alg) => (a.id, a)) }
    PrimTest.parser

/-- The integers of the List that an algorithm returns. -/
def result (main : Name) : Option (List Int) :=
  match start program (host .v8) main [] (0 : Nat) with
  | .error _ => none
  | .ok c => match run 3000 program (host .v8) c [] with
    | .done (.completion _ (.list r) _) c _ => ((model .v8).elems c.store r).mapM fun
      | .math (.int n) => some n
      | _ => none
    | _ => none

/-- spec 012 FR8 (§23.1.3.30.1): fewer than 8 values are inserted one after the other, each by halving what is sorted. -/
theorem sorts_a_short_array_as_v8 : result n%"Five" = some ([1, 2, 3, 4, 5] ++ [13, 23, 21, 52, 53, 43, 45]) := by
  decide +kernel

/-- spec 012 FR8 (§23.1.3.30.1, §23.1.3.34): `toSorted` looks for what is in order already also when there are fewer than 8, so the same five values are compared in another sequence. -/
theorem sorts_a_short_copy_as_v8 : result n%"Copied" = some ([1, 2, 3, 4, 5] ++ [13, 21, 23, 21, 52, 53, 43, 45]) := by
  decide +kernel

/-- spec 012 FR8 (§23.1.3.30.1): from 8 values on, those that are in order already are found first, or in the opposite one. -/
theorem sorts_an_array_as_v8 :
    result n%"Eight" = some ([1, 2, 3, 4, 5, 7, 8, 9] ++ [13, 21, 23, 21, 52, 53, 43, 45, 93, 95, 74, 79, 75, 84, 87, 89]) ∧
    result n%"Descending" = some ([2, 3, 4, 5, 6, 7, 8, 9] ++ [89, 78, 67, 56, 45, 34, 23]) := by
  decide +kernel

/-- spec 012 FR8 (§23.2.3.29): the values of a TypedArray are sorted by halves. -/
theorem sorts_a_typed_array_as_v8 : result n%"Typed" =
    some ([1, 2, 3, 5, 7, 8, 9] ++ [39, 53, 59, 17, 28, 12, 72, 78, 31, 32, 37, 57, 97, 98]) := by
  decide +kernel

end EcmaEngine.SortTest
