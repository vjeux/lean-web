import EcmaEngine.SortedArrayTest
import EcmaEngine.SortedTypedTest

/-!
# Every List of up to five values comes out in order

The kernel runs the steps of a sort for each of them and for every consistent comparator (`EcmaEngine.SortedStepsTest`): for up to four values here, and for five in two modules of their own.
-/

namespace EcmaEngine.SortedTest

open Ecma Ecma.Machine Ecma.Terms

theorem array_0 : allSorted n%"Array" 0 (orders 0) = true := by decide +kernel
theorem array_1 : allSorted n%"Array" 1 (orders 1) = true := by decide +kernel
theorem array_2 : allSorted n%"Array" 2 (orders 2) = true := by decide +kernel
theorem array_3 : allSorted n%"Array" 3 (orders 3) = true := by decide +kernel
theorem array_4 : allSorted n%"Array" 4 (orders 4) = true := by decide +kernel
theorem copy_0 : allSorted n%"Copy" 0 (orders 0) = true := by decide +kernel
theorem copy_1 : allSorted n%"Copy" 1 (orders 1) = true := by decide +kernel
theorem copy_2 : allSorted n%"Copy" 2 (orders 2) = true := by decide +kernel
theorem copy_3 : allSorted n%"Copy" 3 (orders 3) = true := by decide +kernel
theorem copy_4 : allSorted n%"Copy" 4 (orders 4) = true := by decide +kernel
theorem typed_0 : allSorted n%"Typed" 0 (orders 0) = true := by decide +kernel
theorem typed_1 : allSorted n%"Typed" 1 (orders 1) = true := by decide +kernel
theorem typed_2 : allSorted n%"Typed" 2 (orders 2) = true := by decide +kernel
theorem typed_3 : allSorted n%"Typed" 3 (orders 3) = true := by decide +kernel
theorem typed_4 : allSorted n%"Typed" 4 (orders 4) = true := by decide +kernel

/-- spec 012 FR8 (§23.1.3.30.1): what the steps give for up to five values is a sort of them, whatever consistent comparator there is: a permutation of the values, in the order of the comparator, and
stable. The values are the integers from 0 on, which stand for any others, for the steps do nothing with a value but pass it to the comparator (whoever reads the eleven operations sees that; no theorem says it);
and a comparator is what it says of two values. This is
checked for these lengths alone: the kernel runs the steps for every order that there is. -/
theorem lists_of_up_to_five_are_sorted {M : Model} {n : Nat} (hn : n ≤ 5) {main : Name} (hm : main = n%"Array" ∨ main = n%"Typed") {obj : Ref}
    {Calls : Nat → Nat → M.Store → Option (Value M × M.Store) → Prop} {compare : Nat → Nat → NumberView} (h : ConsistentComparator (M := M) (· < n) obj Calls compare) :
    ∃ new π, sorted main n (fun _ => says compare) = some new ∧ IsSortOf new (List.range n) compare π := by
  obtain ⟨ranks, hr, hc⟩ := every_comparator_is_an_order h
  have length : ranks.length = n := length_of_orders hr
  obtain ⟨os, ho, all⟩ : ∃ os, ranks ∈ os ∧ allSorted main n os = true := by
    rcases hm with rfl | rfl
    · match n, hn with
      | 0, _ => exact ⟨_, hr, array_0⟩
      | 1, _ => exact ⟨_, hr, array_1⟩
      | 2, _ => exact ⟨_, hr, array_2⟩
      | 3, _ => exact ⟨_, hr, array_3⟩
      | 4, _ => exact ⟨_, hr, array_4⟩
      | 5, _ => exact array_5 hr
    · match n, hn with
      | 0, _ => exact ⟨_, hr, typed_0⟩
      | 1, _ => exact ⟨_, hr, typed_1⟩
      | 2, _ => exact ⟨_, hr, typed_2⟩
      | 3, _ => exact ⟨_, hr, typed_3⟩
      | 4, _ => exact ⟨_, hr, typed_4⟩
      | 5, _ => exact typed_5 hr
  obtain ⟨new, hnew, order⟩ := allSorted_spec all ho (answer' := fun _ => says compare) fun _ x y hx hy => by
    obtain ⟨lt, eq⟩ := hc x y hx hy
    simp only [says, answer, lt, eq, Nat.blt_eq, Nat.beq_eq]
  refine ⟨new, fun j => new.idxOf j, hnew, ?_⟩
  subst length
  exact isSortOf order fun x y hx hy => ⟨(hc x y hx hy).1.mp, (hc x y hx hy).2.mp⟩

/-- spec 012 FR8 (§23.1.3.30.1, §23.1.3.34): the same for the copy that `toSorted` makes, whose values are compared in another sequence: up to four of them. -/
theorem copies_of_up_to_four_are_sorted {M : Model} {n : Nat} (hn : n ≤ 4) {obj : Ref}
    {Calls : Nat → Nat → M.Store → Option (Value M × M.Store) → Prop} {compare : Nat → Nat → NumberView} (h : ConsistentComparator (M := M) (· < n) obj Calls compare) :
    ∃ new π, sorted n%"Copy" n (fun _ => says compare) = some new ∧ IsSortOf new (List.range n) compare π := by
  obtain ⟨ranks, hr, hc⟩ := every_comparator_is_an_order h
  have length : ranks.length = n := length_of_orders hr
  have all : allSorted n%"Copy" n (orders n) = true := by
    match n, hn with
    | 0, _ => exact copy_0
    | 1, _ => exact copy_1
    | 2, _ => exact copy_2
    | 3, _ => exact copy_3
    | 4, _ => exact copy_4
  obtain ⟨new, hnew, order⟩ := allSorted_spec all hr (answer' := fun _ => says compare) fun _ x y hx hy => by
    obtain ⟨lt, eq⟩ := hc x y hx hy
    simp only [says, answer, lt, eq, Nat.blt_eq, Nat.beq_eq]
  refine ⟨new, fun j => new.idxOf j, hnew, ?_⟩
  subst length
  exact isSortOf order fun x y hx hy => ⟨(hc x y hx hy).1.mp, (hc x y hx hy).2.mp⟩

end EcmaEngine.SortedTest
