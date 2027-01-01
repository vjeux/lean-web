import Wasm.Text.Parser
import Wasm.Validation.Opcodes

/-!
# The document's validation algorithm on texts

The function of a text, as opcodes, checked as `appendix/algorithm.rst` has it, and the same module by validation. That both say the same of every expression follows from `Wasm.Algorithm.is_the_rules`; here are the modules for which
the page's own words would say something else, and a few of each kind (spec 016 FR16).
-/

namespace Wasm.Test.Algorithm

open Wasm.Algorithm Wasm.Validation

/-- What the algorithm says of the only function of a text, if the document shows each of its instructions, and whether the module is valid. -/
def both (text : String) : Option (Bool × Bool) := do
  let m ← (Text.parse text).toOption
  let (C, _, _) ← (surroundings m).toOption
  let f ← m.funcs.head?
  let (ts, us) ← (functype C f.typeidx).toOption
  let more ← (f.locals.mapM fun l => valtype C l.valtype).toOption
  let K := { C with locals := (ts ++ more).toArray, labels := [us], results := some us }
  let ops ← flats K f.expr
  return (accepts ops (State.start K us (ts.map (fun _ => true) ++ more.map defaultable).toArray), (Wasm.validate m).toOption.isSome)

/-- Both say that it is valid. -/
def valid (text : String) : Bool := both text = some (true, true)

/-- Both say that it is not. -/
def invalid (text : String) : Bool := both text = some (false, false)

/-- spec 016 FR16: **the three cases in which the page differs from the rules** (`wasm-validation-algorithm`): a label that is wider than the type of a cast, an `if` without `else` that leaves a value, and a clause for a reference that can't be null. -/
def the_rules_are_followed_where_the_page_differs : Bool :=
  valid "(func (param anyref) (result anyref) (block $l (result anyref) (br_on_cast $l anyref i31ref (local.get 0))))" ∧ valid "(func (param anyref) (result i31ref) (block $l (result i31ref) (br_on_cast $l anyref i31ref (local.get 0)) (unreachable)))" ∧
  invalid "(func (param i32) (result i32) (local.get 0) (if (result i32) (then (local.get 0))))" ∧ valid "(func (param i32) (result i32) (local.get 0) (local.get 0) (if (param i32) (result i32) (then)))" ∧
  valid "(func (result (ref exn)) (block $l (result (ref exn)) (try_table (catch_all_ref $l)) (unreachable)))" ∧
  valid "(tag $e (param i32)) (func (result i32 (ref exn)) (block $l (result i32 (ref exn)) (try_table (catch_ref $e $l)) (unreachable)))" ∧
  invalid "(tag $e (param i32)) (func (result i32) (block $l (result i32) (try_table (catch_ref $e $l)) (unreachable)))"

#guard the_rules_are_followed_where_the_page_differs

/-- spec 016 FR16: **blocks, branches, locals, calls and structures**, each once right and once wrong. -/
def the_algorithm_says_what_the_rules_say : Bool :=
  valid "(func (param i32) (local i32) (block (loop (br_if 0 (local.get 0)) (br_if 1 (local.get 1)) (local.set 1 (i32.add (local.get 0) (local.get 1))))))" ∧
  invalid "(func (param i32) (local i32) (block (loop (br_if 2 (local.get 0)) (br 3))))" ∧
  -- Behind a branch there are operands of every type, and what is pushed has its own.
  valid "(func (result i32) (unreachable) (i32.add))" ∧ valid "(func (result i32) (block (br 0) (drop) (drop)) (return (unreachable)))" ∧ invalid "(func (param i64) (unreachable) (local.get 0) (i32.add) (drop))" ∧
  valid "(func (param i32) (result i32) (block (result i32) (block (result i32) (local.get 0) (local.get 0) (br_table 0 1 0))))" ∧ invalid "(func (param i32) (block (result i32) (block (local.get 0) (br_table 0 1))) (drop))" ∧
  -- A local without a default has a value only behind the block in which it is set.
  valid "(func (param (ref func)) (local (ref func)) (local.set 1 (local.get 0)) (drop (local.get 1)))" ∧ invalid "(func (param (ref func)) (local (ref func)) (block (local.set 1 (local.get 0))) (drop (local.get 1)))" ∧
  invalid "(func (local (ref func)) (drop (local.get 0)))" ∧
  valid "(type $t (func (param i32) (result i64))) (func (param (ref null $t) i32) (result i64) (return_call_ref $t (local.get 1) (local.get 0)))" ∧
  invalid "(type $t (func (param i32) (result i64))) (func (param (ref null $t) i32) (return_call_ref $t (local.get 1) (local.get 0)))" ∧
  valid "(type $s (struct (field (mut i8)) (field i64))) (func (param i32 i64) (struct.set $s 0 (struct.new $s (local.get 0) (local.get 1)) (local.get 0)))" ∧
  invalid "(type $s (struct (field (mut i8)) (field i64))) (func (param i32 i64) (struct.set $s 1 (struct.new $s (local.get 0) (local.get 1)) (local.get 1)))" ∧
  invalid "(func (param anyref) (result i32) (drop (select (local.get 0) (local.get 0) (ref.is_null (local.get 0)))) (ref.test (ref i31) (local.get 0)))" ∧
  valid "(func (param anyref) (result i32) (drop (select (result anyref) (local.get 0) (local.get 0) (ref.is_null (local.get 0)))) (ref.test (ref i31) (local.get 0)))" ∧
  -- An instruction that the page doesn't show has no opcode there.
  both "(func (result i32) (i32.const 1))" = none

#guard the_algorithm_says_what_the_rules_say

end Wasm.Test.Algorithm
