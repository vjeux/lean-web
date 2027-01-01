import EcmaEngine.Created1Test
import EcmaEngine.Created2Test
import EcmaEngine.Created3Test
import EcmaEngine.Created4Test
import EcmaEngine.Created5Test

/-!
# Each built-in function is what CreateBuiltinFunction creates (§10.3.4)

"Each built-in function defined in this specification is created by calling the CreateBuiltinFunction abstract operation." A new realm makes the functions of its table in one step,
with `Machine.Realm.newFunction`. Here the kernel runs the operation itself, with the behaviour, the length and the name of a function of the table, and compares the two objects:
their slots and internal methods with the values, and their properties with the attributes and in their order.
-/

namespace EcmaEngine.BuiltinFunctionTest

open Ecma Ecma.Notation Machine EcmaEngine.FunctionsTest

theorem of_parts (n : Nat) (fs : List (Name × Place × FunctionObject)) (h : ∀ i, i < n → areCreated ((fs.drop (40 * i)).take 40) = true) :
    areCreated (fs.take (40 * n)) = true := by
  induction n with
  | zero => simp [areCreated]
  | succ n ih =>
    have h₁ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h₂ := h n (Nat.lt_succ_self n)
    unfold areCreated at *
    rw [Nat.mul_succ, List.take_add, List.all_append, h₁, h₂]
    rfl

/-- spec 010 FR12 (§10.3.4): "Each built-in function defined in this specification is created by calling the CreateBuiltinFunction abstract operation": each of the 586 functions of the
realm of ES2026 with Annex B, with the two places of the one that only SpiderMonkey has (`internal-error`), those that are getters and setters too, is the object that the operation creates, and those of ES2026 without the annex are among them. The functions that steps
create all come from the operation itself (`UsesTest.uses_are_listed`). -/
theorem functions_are_created : areCreated (functions Ecma.Gen.Es2026.AnnexB.program) = true ∧ (functions Ecma.Gen.Es2026.AnnexB.program).length = 586 ∧
    (functions Ecma.Gen.Es2026.program).all (fun (x, p, f) => (functions Ecma.Gen.Es2026.AnnexB.program).any fun (x', p', f') =>
      Nat.beq f.alg f'.alg && Nat.beq x x' && p == p' && f == f') = true := by
  have hn : (functions Ecma.Gen.Es2026.AnnexB.program).length = 586 := by decide +kernel
  refine ⟨?_, hn, by decide +kernel⟩
  have h := of_parts 15 (functions Ecma.Gen.Es2026.AnnexB.program) fun i hi => by
    match i, hi with
    | 0, _ => exact part0
    | 1, _ => exact part1
    | 2, _ => exact part2
    | 3, _ => exact part3
    | 4, _ => exact part4
    | 5, _ => exact part5
    | 6, _ => exact part6
    | 7, _ => exact part7
    | 8, _ => exact part8
    | 9, _ => exact part9
    | 10, _ => exact part10
    | 11, _ => exact part11
    | 12, _ => exact part12
    | 13, _ => exact part13
    | 14, _ => exact part14
  rwa [List.take_of_length_le (by rw [hn]; decide)] at h

/-- spec 010 FR12, spec 005 FR13: a function with another length, another name, another algorithm or a [[Construct]] is another object. -/
theorem others_are_not :
    let f : FunctionObject := { alg := n%"F", length := 1, name := u%"f" }
    let Q := lower (parts { Ecma.Gen.Es2026.program with intrinsics := .leaf, globals := [.data (.string u%"f") (.function f) true false true] }) KernelTest.parser
    let w := place Q
    let made := created Q w (.value (.string u%"f")) f
    let isMade (f : FunctionObject) : Bool :=
      match made, Machine.Realm.newFunction { prog := Q, callers := [], context := [], agent := w.agent } w.realm w.proto true f w.store with
      | some (o, σ), (o', σ') => areAlike o σ o' σ'
      | none, _ => false
    isMade f = true ∧ [{ f with length := 2 }, { f with name := u%"g" }, { f with alg := n%"G" }, { f with constructor := true }, { f with async := true }].all
      (fun g => !isMade g) = true := by decide +kernel

end EcmaEngine.BuiltinFunctionTest
